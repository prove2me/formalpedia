-- Prove2me | Theorems.hex_00.hex_0d.Thm_family046_exact_margin_and_frattini
-- name    : family046_exact_margin_and_frattini
-- status  : Open
-- author  : @queelius
-- created : 2026-12-11T14:04:15.253633+00:00
-- url     : https://prove2.me/theorems/000d7a0b-d4ad-576b-9048-5dd754f01eb2
-- title:
--   The Family 046 Frattini involution, exact margin and sharp majorant cutoff
-- statement:
--   For every odd shift class modulo four, the explicit truncated coefficient model over the two-element field satisfies the involution, translation and weight-one identities. Both possible second coordinates give the stated differential. The inverse certificates check the relator bases. The split-coordinate proof gives a direct sum and equality of the differential kernel and image. For the corresponding weight polynomials, at t = 49/200 the exact margin is −526513251003/64000000000000, below −1/125. The monodromy majorant 97 t (4t)^J/(1−4t) is below 1/100 exactly at J at least 579. Five thresholds are located in grid intervals of width 10^−12, with the paper’s bounding route controlled by the larger endpoint condition. These calculations concern the finite coefficient model and numerical inputs. The Magnus bounds and geometry belong to the manuscript. Alexander Richard Towell contributed with Anthropic Claude assistance on the original exact packet and OpenAI Codex assistance on the Lean proof.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/8e77c3dc7974e6d47658badabc5a91967d3aed50/rows/046/involution_margin/lean

import Mathlib

set_option autoImplicit false

namespace Family046

/-- A mask encodes coefficients on the ordered monomials ξ^a η^c, a,c < 4. -/
abbrev Coefficients := Nat
abbrev Columns := Nat → Coefficients

def monomial (a c : ℕ) : Coefficients :=
  if a < 4 && c < 4 then 1 <<< (4 * a + c) else 0

def support (x : Coefficients) : List ℕ :=
  (List.range 16).filter fun j => x.testBit j

def multiply (x y : Coefficients) : Coefficients :=
  (support x).foldl (fun r a =>
    (support y).foldl (fun r c =>
      r ^^^ monomial (a / 4 + c / 4) (a % 4 + c % 4)) r) 0

def power (x : Coefficients) : ℕ → Coefficients
  | 0 => monomial 0 0
  | n + 1 => multiply x (power x n)

def act (op : Columns) (x : Coefficients) : Coefficients :=
  (support x).foldl (fun r k => r ^^^ op k) 0

def shiftBasis (k : ℕ) : Coefficients := monomial (k / 4) (k % 4)
def xi : Coefficients := monomial 1 0
def eta : Coefficients := monomial 0 1
def unitMask : Coefficients := monomial 0 0
def invertXi : Coefficients := xi ^^^ monomial 2 0 ^^^ monomial 3 0
def invertEta : Coefficients := eta ^^^ monomial 0 2 ^^^ monomial 0 3

def shiftLinear (a c : ℕ) : Coefficients :=
  (a % 2 * xi) ^^^ (c % 2 * eta)

/-- The substitution of the involution in the truncated polynomial model. -/
def sigma (a c : ℕ) : Columns :=
  let prefactor := multiply (power (unitMask ^^^ xi) a) (power (unitMask ^^^ eta) c)
  fun k => multiply prefactor (multiply (power invertXi (k / 4)) (power invertEta (k % 4)))

def sigmaMinusIdentity (a c : ℕ) (k : ℕ) : Coefficients :=
  sigma a c k ^^^ shiftBasis k

def totalDegree (k : ℕ) : ℕ := k / 4 + k % 4

def degreePart (d : ℕ) (x : Coefficients) : Coefficients :=
  ((support x).filter fun k => totalDegree k == d).foldl
    (fun y k => y ^^^ shiftBasis k) 0

/-- The weight-one formula u + ξ²∂ξ + η²∂η, on each original monomial. -/
def dColumn (u : Coefficients) (k : ℕ) : Coefficients :=
  let a := k / 4
  let c := k % 4
  multiply u (shiftBasis k) ^^^
    (a % 2 * monomial (a + 1) c) ^^^ (c % 2 * monomial a (c + 1))

def allColumns (check : ℕ → Bool) : Bool := (List.range 16).all check

def checkInvolution (a c : ℕ) : Bool := allColumns fun k =>
    act (sigma a c) (sigma a c k) == shiftBasis k &&
    act (sigma a c) (multiply (unitMask ^^^ xi) (sigma a c k)) ==
      multiply (unitMask ^^^ invertXi) (shiftBasis k) &&
    act (sigma a c) (multiply (unitMask ^^^ eta) (sigma a c k)) ==
      multiply (unitMask ^^^ invertEta) (shiftBasis k)

def checkLeading (a c : ℕ) : Bool := allColumns fun k =>
    (support (sigmaMinusIdentity a c k)).all (fun l => totalDegree k < totalDegree l) &&
    degreePart (totalDegree k + 1) (sigmaMinusIdentity a c k) == dColumn (shiftLinear a c) k

def coordinateColumns (u v : Coefficients) : Columns :=
  fun k => multiply (power u (k / 4)) (power v (k % 4))

def alternateD (u v : Coefficients) (a c : ℕ) : Coefficients :=
    ((1 + a) % 2 * multiply (power u (a + 1)) (power v c)) ^^^
    (c % 2 * multiply (power u a) (power v (c + 1)))

/-- Invert the two by two matrix of the two distinct nonzero linear forms. -/
def inverseForms (u v : Coefficients) : Coefficients × Coefficients :=
    ((if v.testBit 1 then xi else 0) ^^^ (if u.testBit 1 then eta else 0),
     (if v.testBit 4 then xi else 0) ^^^ (if u.testBit 4 then eta else 0))

def checkCoordinates (u v : Coefficients) : Bool :=
  let forward := coordinateColumns u v
  let linInv := inverseForms u v
  let backward := coordinateColumns linInv.1 linInv.2
  allColumns fun k =>
    act forward (backward k) == shiftBasis k &&
    act backward (forward k) == shiftBasis k &&
    act (dColumn u) (forward k) == alternateD u v (k / 4) (k % 4) &&
    act (dColumn u) (dColumn u k) == 0

def nonzeroForms : List Coefficients := [xi, eta, xi ^^^ eta]

def checkBothCoordinates (u : Coefficients) : Bool :=
  nonzeroForms.all fun v => (v == u) || checkCoordinates u v

/-- Each tuple holds the even and odd coefficient sets in the u-coordinate. -/
abbrev EvenCoefficients := Fin 2 → Fin 4 → ZMod 2
abbrev SplitCoefficients := EvenCoefficients × EvenCoefficients

def vDerivation (x : EvenCoefficients) : EvenCoefficients :=
  fun a b => if b = 2 then x a 1 else 0

def dSplit (x : SplitCoefficients) : SplitCoefficients :=
  (vDerivation x.1, x.1 + vDerivation x.2)

/-- A concrete direct-sum isomorphism sends (c,c') to c + d(c'). -/
def evenPlusImage (x : EvenCoefficients × EvenCoefficients) : SplitCoefficients :=
  (x.1 + vDerivation x.2, x.2)

def recoverEvenAndImage (x : SplitCoefficients) : EvenCoefficients × EvenCoefficients :=
  (x.1 - vDerivation x.2, x.2)

/-- Candidate inverses indexed by shift, second coordinate, and column family. -/
def relatorWitnesses : Array (Array (Array (Array Nat))) := #[
  #[#[], #[], #[]],
  #[#[#[1, 256, 16, 4096, 2, 3596, 32, 57536, 4, 1024, 64, 16384, 8, 2048, 128, 32768], #[1, 257, 16, 4112, 2, 3586, 32, 57376, 4, 1028, 64, 16448, 8, 2056, 128, 32896]], #[], #[#[1, 256, 16, 4096, 258, 10812, 4128, 41152, 20, 5120, 64, 16384, 5160, 10240, 16512, 32768], #[1, 257, 16, 4112, 259, 10774, 4144, 41056, 20, 5140, 64, 16448, 5180, 10280, 16576, 32896]]],
  #[#[], #[], #[]],
  #[#[#[1, 4368, 16, 4096, 2, 61164, 32, 57536, 4, 17472, 64, 16384, 8, 34944, 128, 32768], #[1, 4353, 16, 4112, 2, 60930, 32, 57376, 4, 17412, 64, 16448, 8, 34824, 128, 32896]], #[], #[#[1, 4368, 16, 4096, 4370, 35484, 4128, 41152, 20, 21568, 64, 16384, 21608, 43136, 16512, 32768], #[1, 4353, 16, 4112, 4355, 35350, 4144, 41056, 20, 21524, 64, 16448, 21564, 43048, 16576, 32896]]],
  #[#[], #[#[1, 2, 4, 8, 256, 3596, 1024, 2048, 16, 32, 64, 128, 4096, 57536, 16384, 32768], #[1, 2, 4, 8, 257, 3586, 1028, 2056, 16, 32, 64, 128, 4112, 57376, 16448, 32896]], #[#[1, 258, 20, 5160, 256, 10812, 5120, 10240, 16, 4128, 64, 16512, 4096, 41152, 16384, 32768], #[1, 259, 20, 5180, 257, 10774, 5140, 10280, 16, 4144, 64, 16576, 4112, 41056, 16448, 32896]]],
  #[#[#[1, 770, 20, 15400, 2, 512, 40, 10240, 4, 3080, 64, 49280, 8, 2048, 128, 32768], #[1, 769, 20, 15380, 2, 514, 40, 10280, 4, 3076, 64, 49216, 8, 2056, 128, 32896]], #[#[1, 2, 4, 8, 770, 512, 3080, 2048, 20, 40, 64, 128, 15400, 10240, 49280, 32768], #[1, 2, 4, 8, 769, 514, 3076, 2056, 20, 40, 64, 128, 15380, 10280, 49216, 32896]], #[]],
  #[#[], #[#[1, 2, 4, 8, 1284, 1540, 1024, 2048, 16, 32, 64, 128, 20544, 24640, 16384, 32768], #[1, 2, 4, 8, 1281, 1538, 1028, 2056, 16, 32, 64, 128, 20496, 24608, 16448, 32896]], #[#[1, 5398, 20, 5160, 5396, 532, 5120, 10240, 16, 20576, 64, 16512, 20544, 8256, 16384, 32768], #[1, 5379, 20, 5180, 5377, 534, 5140, 10280, 16, 20528, 64, 16576, 20496, 8288, 16448, 32896]]],
  #[#[#[1, 16190, 20, 15400, 2, 10792, 40, 10240, 4, 52424, 64, 49280, 8, 34944, 128, 32768], #[1, 16129, 20, 15380, 2, 10754, 40, 10280, 4, 52228, 64, 49216, 8, 34824, 128, 32896]], #[#[1, 2, 4, 8, 3854, 2568, 3080, 2048, 20, 40, 64, 128, 64744, 43136, 49280, 32768], #[1, 2, 4, 8, 3841, 2562, 3076, 2056, 20, 40, 64, 128, 64532, 43048, 49216, 32896]], #[]],
  #[#[], #[], #[]],
  #[#[#[1, 1284, 16, 20544, 2, 1540, 32, 24640, 4, 1024, 64, 16384, 8, 2048, 128, 32768], #[1, 1281, 16, 20496, 2, 1538, 32, 24608, 4, 1028, 64, 16448, 8, 2056, 128, 32896]], #[], #[#[1, 5396, 16, 20544, 5398, 532, 20576, 8256, 20, 5120, 64, 16384, 5160, 10240, 16512, 32768], #[1, 5377, 16, 20496, 5379, 534, 20528, 8288, 20, 5140, 64, 16448, 5180, 10280, 16576, 32896]]],
  #[#[], #[], #[]],
  #[#[#[1, 21844, 16, 20544, 2, 26212, 32, 24640, 4, 17472, 64, 16384, 8, 34944, 128, 32768], #[1, 21761, 16, 20496, 2, 26114, 32, 24608, 4, 17412, 64, 16448, 8, 34824, 128, 32896]], #[], #[#[1, 17732, 16, 20544, 17734, 8756, 20576, 8256, 20, 21568, 64, 16384, 21608, 43136, 16512, 32768], #[1, 17665, 16, 20496, 17667, 8726, 20528, 8288, 20, 21524, 64, 16448, 21564, 43048, 16576, 32896]]],
  #[#[], #[#[1, 2, 4, 8, 4368, 61164, 17472, 34944, 16, 32, 64, 128, 4096, 57536, 16384, 32768], #[1, 2, 4, 8, 4353, 60930, 17412, 34824, 16, 32, 64, 128, 4112, 57376, 16448, 32896]], #[#[1, 4370, 20, 21608, 4368, 35484, 21568, 43136, 16, 4128, 64, 16512, 4096, 41152, 16384, 32768], #[1, 4355, 20, 21564, 4353, 35350, 21524, 43048, 16, 4144, 64, 16576, 4112, 41056, 16448, 32896]]],
  #[#[#[1, 3854, 20, 64744, 2, 2568, 40, 43136, 4, 3080, 64, 49280, 8, 2048, 128, 32768], #[1, 3841, 20, 64532, 2, 2562, 40, 43048, 4, 3076, 64, 49216, 8, 2056, 128, 32896]], #[#[1, 2, 4, 8, 16190, 10792, 52424, 34944, 20, 40, 64, 128, 15400, 10240, 49280, 32768], #[1, 2, 4, 8, 16129, 10754, 52228, 34824, 20, 40, 64, 128, 15380, 10280, 49216, 32896]], #[]],
  #[#[], #[#[1, 2, 4, 8, 21844, 26212, 17472, 34944, 16, 32, 64, 128, 20544, 24640, 16384, 32768], #[1, 2, 4, 8, 21761, 26114, 17412, 34824, 16, 32, 64, 128, 20496, 24608, 16448, 32896]], #[#[1, 17734, 20, 21608, 17732, 8756, 21568, 43136, 16, 20576, 64, 16512, 20544, 8256, 16384, 32768], #[1, 17667, 20, 21564, 17665, 8726, 21524, 43048, 16, 20528, 64, 16576, 20496, 8288, 16448, 32896]]],
  #[#[#[1, 62450, 20, 64744, 2, 41632, 40, 43136, 4, 52424, 64, 49280, 8, 34944, 128, 32768], #[1, 62209, 20, 64532, 2, 41474, 40, 43048, 4, 52228, 64, 49216, 8, 34824, 128, 32896]], #[#[1, 2, 4, 8, 62450, 41632, 52424, 34944, 20, 40, 64, 128, 64744, 43136, 49280, 32768], #[1, 2, 4, 8, 62209, 41474, 52228, 34824, 20, 40, 64, 128, 64532, 43048, 49216, 32896]], #[]]
]

def complementColumns (u v : Coefficients) (image : Columns) : Columns :=
  fun j =>
    let k := j % 8
    let c := multiply (power u (2 * (k / 4))) (power v (k % 4))
    if j < 8 then c else act image c

def checkBasisInverse (columns inverse : Columns) : Bool := allColumns fun j =>
    act columns (inverse j) == shiftBasis j && act inverse (columns j) == shiftBasis j

def checkRelatorBasis (a c : ℕ) : Bool :=
  let u := shiftLinear a c
  let witnesses := relatorWitnesses[4 * a + c]!
  ((nonzeroForms.zipIdx).all fun (v, index) =>
    (v == u) ||
      let pair := witnesses[index]!
      checkBasisInverse (complementColumns u v (sigmaMinusIdentity a c)) (fun j => (pair[0]!)[j]!) &&
        checkBasisInverse (complementColumns u v (sigma a c)) (fun j => (pair[1]!)[j]!))

def weightPolynomial {K : Type*} [CommRing K] (t : K) : K :=
  3 * t * (1 + t) * (1 + t ^ 2) ^ 2

def generatorPolynomial {K : Type*} [CommRing K] (t : K) : K :=
  3 * t * (1 + t + t ^ 2 + t ^ 3) ^ 2

def paperLower {K : Type*} [Field K] (t : K) : K :=
  3 * t * (1 + t) * (53 / 50) ^ 2

def monodromyMajorant (t : ℚ) (j : ℕ) : ℚ :=
  97 * t * (4 * t) ^ j / (1 - 4 * t)

/-- The bracket integers are endpoints on the denominator-10^12 grid. -/
def RootInCell (f : ℝ → ℝ) (c : ℝ) (k : ℕ) : Prop :=
    ∃ r : ℝ, (k : ℝ) / 10^12 < r ∧ r < (k + 1 : ℕ) / (10^12 : ℝ) ∧
      0 < r ∧ r < 1 / 4 ∧ f r = c ∧
      ∀ t : ℝ, 0 ≤ t →
        (c < f t ↔ r < t) ∧ (c ≤ f t ↔ r ≤ t) ∧ (f t = c ↔ t = r)

/-- The finite polynomial blocks and their direct-sum decomposition. -/
def ExactFrattini : Prop :=
  (∀ a c : Fin 4, shiftLinear a c ≠ 0 →
      checkInvolution a c = true ∧ checkLeading a c = true ∧
      checkBothCoordinates (shiftLinear a c) = true ∧ checkRelatorBasis a c = true) ∧
  Function.LeftInverse recoverEvenAndImage evenPlusImage ∧
  Function.RightInverse recoverEvenAndImage evenPlusImage ∧
  (∀ x : SplitCoefficients, dSplit (dSplit x) = 0) ∧
  (∀ x : SplitCoefficients, dSplit x = 0 ↔ ∃ y : SplitCoefficients, dSplit y = x) ∧
  (∀ x : SplitCoefficients,
    (∃ y : SplitCoefficients, dSplit y = x) ↔ ∃ c : EvenCoefficients, dSplit (c, 0) = x)

/-- The exact polynomial margin, sharp majorant cutoff, and admissible thresholds. -/
def ExactMargin : Prop :=
  (∀ t : ℚ,
    3 * ((t + t^2 + t^3 + t^4) + (t^3 + t^4 + t^5 + t^6)) = weightPolynomial t ∧
      generatorPolynomial t = (1 + t) * weightPolynomial t) ∧
  (let t : ℚ := 49 / 200
   4 * t < 1 ∧ t ^ 2 - 3 / 50 = 1 / 40000 ∧
   paperLower t = 102817827 / 100000000 ∧
   257 / 250 < paperLower t ∧ paperLower t < weightPolynomial t ∧
   weightPolynomial t = 65806513251003 / 64000000000000 ∧
   1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 =
      -526513251003 / 64000000000000 ∧
   1 - generatorPolynomial t + t * weightPolynomial t + 1 / 50 < -1 / 125) ∧
  (∀ j : ℕ, monodromyMajorant (49 / 200) j < 1 / 100 ↔ 579 ≤ j) ∧
  RootInCell weightPolynomial 1 240236142538 ∧
  RootInCell weightPolynomial (51 / 50) 243619510542 ∧
  RootInCell weightPolynomial (257 / 250) 244962033879 ∧
  RootInCell paperLower (257 / 250) 244964504822 ∧
  RootInCell (fun t => t ^ 2) (3 / 50) 244948974278 ∧
  (∃ r : ℝ, 244964504822 / 10^12 < r ∧ r < 244964504823 / 10^12 ∧
    paperLower r = 257 / 250 ∧
    ∀ t : ℝ, 0 ≤ t → (3 / 50 < t ^ 2 ∧ 257 / 250 < paperLower t ↔ r < t)) ∧
  (∀ t : ℝ, (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    1 - generatorPolynomial t + t * weightPolynomial t + a + b < 0) ↔
    1 < weightPolynomial t)

end Family046

theorem family046_exact_margin_and_frattini : Family046.ExactFrattini ∧ Family046.ExactMargin := by sorry
