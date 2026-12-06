-- Prove2me | Theorems.hex_1d.hex_ac.Thm_ssc_d1_sample_children
-- name    : ssc_d1_sample_children
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:43.829329+00:00
-- url     : https://prove2.me/theorems/1dacd2b6-9c57-57cc-8a46-b4b54f7b89b3
-- title:
--   Depth-first child sum computes the deformed contraction
-- statement:
--   For grouped ports, factorized retained entries and a local-plus-tile decomposition of each Cauchy row, the actual two-assignment deformation equals the depth-first weighted sum of the smaller group evaluations.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, recursion identity for deformed samples. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8a.hex_a8.Def_SscGroupedDeformation
import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration

theorem ssc_d1_sample_children {R : Type} [CommRing R] {n r modes : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (A B : (Fin n → Bool) → R) (W : Fin n → Fin n → R)
    (rows : Fin r → ℕ) (position : (Σ g, Fin (rows g)) ≃ Fin n)
    (assignment : ((Fin n → Bool) × (Fin n → Bool)) ≃ (∀ g, Fin (b g)))
    (entry : ∀ g, Fin (b g) → R) (readBit : ∀ g, Fin (rows g) → Fin (b g) → Bool)
    (localValue : ∀ g, Fin (rows g) → Fin (b g) → R)
    (coefficient : ∀ g, Fin (rows g) → Ssc.D1.Incoming m g → R)
    (source : Ssc.D1.SourceForms (R:=R) b m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin modes ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0<p) (precision : (2:R)^p=0)
    (retained : ∀ x y, A y*B x=∏ g, entry g (assignment (x,y) g))
    (readout : ∀ x y g h, y (position ⟨g,h⟩)=readBit g h (assignment (x,y) g))
    (rowValue : ∀ x y g h, (∑ j, W (position ⟨g,h⟩) j * (if x j then 1 else 0)) =
      localValue g h (assignment (x,y) g) +
      ∑ z : Ssc.D1.Incoming m g, coefficient g h z *
        ((2:R)^(tier g z.1 z.2+1)*source g z.1 z.2 (assignment (x,y) z.1))) :
    let P := Ssc.D1.groupedRows rows entry readBit localValue coefficient
    Ssc.D1.deformation A B W = Ssc.D1.visitExponents (fun acc xs =>
      let code := Ssc.D1.readModeWord p order xs
      acc + (2:R)^(Ssc.D1.codeWeight (fun t s z => tier t s z+1) code) *
        Finset.univ.prod (Ssc.D1.codedChild P source code))
      (List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0 := by sorry
