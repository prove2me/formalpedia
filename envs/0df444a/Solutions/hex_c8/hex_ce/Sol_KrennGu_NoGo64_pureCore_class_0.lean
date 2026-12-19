-- Prove2me | solution 1 for KrennGu.NoGo64.pureCore_class_0
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:37:54.398781+00:00
-- url     : https://prove2.me/submissions/7b677e2d-38cf-4362-b521-ceb6fb048d20

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge

set_option autoImplicit false

namespace KrennGu.NoGo64

def cls0_S : Fin 6 → Fin 6 := mkS 0 0 0 0 0 0
def cls0_a0 : Nat := 32767
def cls0_a1 : Nat := 32767
def cls0_a2 : Nat := 0
def cls0_a3 : Nat := 0
def cls0_o0 : List Nat := [0]
def cls0_o1 : List Nat := [0]
def cls0_o2 : List Nat := [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]
def cls0_o3 : List Nat := [16897, 9217, 6145, 16450, 8322, 4354, 16420, 2180, 1284, 8232, 2120, 776, 4144, 1104, 656]
def cls0_aut : List (P6 × P4) := [
  ((0,1,2,3,4,5), (0,1,2,3)),
  ((0,1,2,3,5,4), (0,1,2,3)),
  ((0,1,2,4,3,5), (0,1,2,3)),
  ((0,1,2,4,5,3), (0,1,2,3)),
  ((0,1,2,5,3,4), (0,1,2,3)),
  ((0,1,2,5,4,3), (0,1,2,3)),
  ((0,1,3,2,4,5), (0,1,2,3)),
  ((0,1,3,2,5,4), (0,1,2,3)),
  ((0,1,3,4,2,5), (0,1,2,3)),
  ((0,1,3,4,5,2), (0,1,2,3)),
  ((0,1,3,5,2,4), (0,1,2,3)),
  ((0,1,3,5,4,2), (0,1,2,3)),
  ((0,1,4,2,3,5), (0,1,2,3)),
  ((0,1,4,2,5,3), (0,1,2,3)),
  ((0,1,4,3,2,5), (0,1,2,3)),
  ((0,1,4,3,5,2), (0,1,2,3)),
  ((0,1,4,5,2,3), (0,1,2,3)),
  ((0,1,4,5,3,2), (0,1,2,3)),
  ((0,1,5,2,3,4), (0,1,2,3)),
  ((0,1,5,2,4,3), (0,1,2,3)),
  ((0,1,5,3,2,4), (0,1,2,3)),
  ((0,1,5,3,4,2), (0,1,2,3)),
  ((0,1,5,4,2,3), (0,1,2,3)),
  ((0,1,5,4,3,2), (0,1,2,3)),
  ((0,2,1,3,4,5), (0,1,2,3)),
  ((0,2,1,3,5,4), (0,1,2,3)),
  ((0,2,1,4,3,5), (0,1,2,3)),
  ((0,2,1,4,5,3), (0,1,2,3)),
  ((0,2,1,5,3,4), (0,1,2,3)),
  ((0,2,1,5,4,3), (0,1,2,3)),
  ((0,2,3,1,4,5), (0,1,2,3)),
  ((0,2,3,1,5,4), (0,1,2,3)),
  ((0,2,3,4,1,5), (0,1,2,3)),
  ((0,2,3,4,5,1), (0,1,2,3)),
  ((0,2,3,5,1,4), (0,1,2,3)),
  ((0,2,3,5,4,1), (0,1,2,3)),
  ((0,2,4,1,3,5), (0,1,2,3)),
  ((0,2,4,1,5,3), (0,1,2,3)),
  ((0,2,4,3,1,5), (0,1,2,3)),
  ((0,2,4,3,5,1), (0,1,2,3)),
  ((0,2,4,5,1,3), (0,1,2,3)),
  ((0,2,4,5,3,1), (0,1,2,3)),
  ((0,2,5,1,3,4), (0,1,2,3)),
  ((0,2,5,1,4,3), (0,1,2,3)),
  ((0,2,5,3,1,4), (0,1,2,3)),
  ((0,2,5,3,4,1), (0,1,2,3)),
  ((0,2,5,4,1,3), (0,1,2,3)),
  ((0,2,5,4,3,1), (0,1,2,3)),
  ((0,3,1,2,4,5), (0,1,2,3)),
  ((0,3,1,2,5,4), (0,1,2,3)),
  ((0,3,1,4,2,5), (0,1,2,3)),
  ((0,3,1,4,5,2), (0,1,2,3)),
  ((0,3,1,5,2,4), (0,1,2,3)),
  ((0,3,1,5,4,2), (0,1,2,3)),
  ((0,3,2,1,4,5), (0,1,2,3)),
  ((0,3,2,1,5,4), (0,1,2,3)),
  ((0,3,2,4,1,5), (0,1,2,3)),
  ((0,3,2,4,5,1), (0,1,2,3)),
  ((0,3,2,5,1,4), (0,1,2,3)),
  ((0,3,2,5,4,1), (0,1,2,3)),
  ((0,3,4,1,2,5), (0,1,2,3)),
  ((0,3,4,1,5,2), (0,1,2,3)),
  ((0,3,4,2,1,5), (0,1,2,3)),
  ((0,3,4,2,5,1), (0,1,2,3)),
  ((0,3,4,5,1,2), (0,1,2,3)),
  ((0,3,4,5,2,1), (0,1,2,3)),
  ((0,3,5,1,2,4), (0,1,2,3)),
  ((0,3,5,1,4,2), (0,1,2,3)),
  ((0,3,5,2,1,4), (0,1,2,3)),
  ((0,3,5,2,4,1), (0,1,2,3)),
  ((0,3,5,4,1,2), (0,1,2,3)),
  ((0,3,5,4,2,1), (0,1,2,3)),
  ((0,4,1,2,3,5), (0,1,2,3)),
  ((0,4,1,2,5,3), (0,1,2,3)),
  ((0,4,1,3,2,5), (0,1,2,3)),
  ((0,4,1,3,5,2), (0,1,2,3)),
  ((0,4,1,5,2,3), (0,1,2,3)),
  ((0,4,1,5,3,2), (0,1,2,3)),
  ((0,4,2,1,3,5), (0,1,2,3)),
  ((0,4,2,1,5,3), (0,1,2,3)),
  ((0,4,2,3,1,5), (0,1,2,3)),
  ((0,4,2,3,5,1), (0,1,2,3)),
  ((0,4,2,5,1,3), (0,1,2,3)),
  ((0,4,2,5,3,1), (0,1,2,3)),
  ((0,4,3,1,2,5), (0,1,2,3)),
  ((0,4,3,1,5,2), (0,1,2,3)),
  ((0,4,3,2,1,5), (0,1,2,3)),
  ((0,4,3,2,5,1), (0,1,2,3)),
  ((0,4,3,5,1,2), (0,1,2,3)),
  ((0,4,3,5,2,1), (0,1,2,3)),
  ((0,4,5,1,2,3), (0,1,2,3)),
  ((0,4,5,1,3,2), (0,1,2,3)),
  ((0,4,5,2,1,3), (0,1,2,3)),
  ((0,4,5,2,3,1), (0,1,2,3)),
  ((0,4,5,3,1,2), (0,1,2,3)),
  ((0,4,5,3,2,1), (0,1,2,3)),
  ((0,5,1,2,3,4), (0,1,2,3)),
  ((0,5,1,2,4,3), (0,1,2,3)),
  ((0,5,1,3,2,4), (0,1,2,3)),
  ((0,5,1,3,4,2), (0,1,2,3)),
  ((0,5,1,4,2,3), (0,1,2,3)),
  ((0,5,1,4,3,2), (0,1,2,3)),
  ((0,5,2,1,3,4), (0,1,2,3)),
  ((0,5,2,1,4,3), (0,1,2,3)),
  ((0,5,2,3,1,4), (0,1,2,3)),
  ((0,5,2,3,4,1), (0,1,2,3)),
  ((0,5,2,4,1,3), (0,1,2,3)),
  ((0,5,2,4,3,1), (0,1,2,3)),
  ((0,5,3,1,2,4), (0,1,2,3)),
  ((0,5,3,1,4,2), (0,1,2,3)),
  ((0,5,3,2,1,4), (0,1,2,3)),
  ((0,5,3,2,4,1), (0,1,2,3)),
  ((0,5,3,4,1,2), (0,1,2,3)),
  ((0,5,3,4,2,1), (0,1,2,3)),
  ((0,5,4,1,2,3), (0,1,2,3)),
  ((0,5,4,1,3,2), (0,1,2,3)),
  ((0,5,4,2,1,3), (0,1,2,3)),
  ((0,5,4,2,3,1), (0,1,2,3)),
  ((0,5,4,3,1,2), (0,1,2,3)),
  ((0,5,4,3,2,1), (0,1,2,3)),
]
def cls0_wit : ValTree := ValTree.node 153201595117469696 78 (ValTree.node 45194396815065088 30 (ValTree.node 27320735793938432 41 (ValTree.node 23098611143278592 47 (ValTree.node 23087546233782272 19 (ValTree.node 23083224422940672 92 (ValTree.node 23082326774775808 66 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23085623162175488 42 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23090844768665600 21 (ValTree.node 23089787132968960 94 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23098578931023872 71 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27309670884442112 15 (ValTree.node 27305413498109952 60 (ValTree.node 27304258151907328 116 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27307522327052288 118 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27312969419325440 13 (ValTree.node 27312008420392960 36 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27320703581683712 65 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 38861689801670656 23 (ValTree.node 38850144929579008 18 (ValTree.node 38845887543246848 68 (ValTree.node 38844380009725952 90 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38848221857972224 43 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38852482465529856 45 (ValTree.node 38852385828765696 95 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38861177626820608 70 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45183331905568768 9 (ValTree.node 45179010094727168 84 (ValTree.node 45177438136696832 110 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45181183348178944 112 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45185669441519616 35 (ValTree.node 45185572804755456 89 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 76711827832045568 11 (ValTree.node 74608499669073920 64 (ValTree.node 74595318414442496 119 (ValTree.node 74591573202960384 114 (ValTree.node 45194876777660416 7 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74592247512825856 62 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74599804507783168 37 (ValTree.node 74595543900225536 39 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74600765506715648 12 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76706380739772416 113 (ValTree.node 76702764377309184 86 (ValTree.node 74609011843923968 17 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76703116564627456 108 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76710770196348928 88 (ValTree.node 76706606225555456 33 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 145813934614511616 20 (ValTree.node 145805416620621824 67 (ValTree.node 76720074169253888 6 (ValTree.node 76719594206658560 31 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 145804871159775232 91 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 145806378693296128 69 (ValTree.node 145806314268786688 93 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 145812973615579136 44 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 153193941485748224 106 (ValTree.node 145822180951719936 22 (ValTree.node 145821700989124608 46 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 153193460449411072 104 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 153195096831950848 59 (ValTree.node 153195032407441408 83 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))))) (ValTree.node 324296633875431424 74 (ValTree.node 289640091792441344 61 (ValTree.node 216216805528567808 72 (ValTree.node 216208670860509184 100 (ValTree.node 153210386915524608 54 (ValTree.node 153202652753166336 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 153210899090374656 1 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 216209151896846336 98 (ValTree.node 216208799709528064 77 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 216209345170374656 53 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 289638455409901568 115 (ValTree.node 216225597326622720 48 (ValTree.node 216216902165331968 27 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 216225629538877440 25 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 289639129719767040 63 (ValTree.node 289638936446238720 117 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 292806620855926784 82 (ValTree.node 289655894050865152 16 (ValTree.node 289644349178773504 14 (ValTree.node 289642426107166720 38 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 289655414088269824 40 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 292805529934233600 107 (ValTree.node 292805177746915328 80 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 292805723207761920 57 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 292822487538860032 0 (ValTree.node 292810942666768384 5 (ValTree.node 292808794109378560 102 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 292821975364009984 55 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 324295190766419968 76 (ValTree.node 324295061917401088 101 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))) (ValTree.node 578783754084941824 81 (ValTree.node 577728575109595136 109 (ValTree.node 324311988383514624 49 (ValTree.node 324298807128883200 96 (ValTree.node 324296698299940864 51 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 324299032614666240 29 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 577728094073257984 111 (ValTree.node 324312020595769344 24 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 577728222922276864 87 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 577736325378080768 34 (ValTree.node 577732064770523136 32 (ValTree.node 577729666031288320 85 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 577733987842129920 8 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 578783625235922944 105 (ValTree.node 577737286377013248 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)))) (ValTree.node 594511713869496320 52 (ValTree.node 578789519004794880 4 (ValTree.node 578785261618462720 58 (ValTree.node 578784299545788416 56 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 578787370447405056 103 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 578792817539678208 2 (ValTree.node 578791759903981568 79 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 594511520595968000 99 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 594515010256896000 28 (ValTree.node 594512675942170624 50 (ValTree.node 594512611517661184 75 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 594514784771112960 97 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 594519270864453632 26 (ValTree.node 594519174227689472 73 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf))))))
def cls0_certs : List (Nat × Nat × Nat × Nat × List Step) := [
  (0, 0, 16897, 8322, [Step.killNM 940 14 0, Step.killNM 1965 14 0, Step.killNM 2611 1 1, Step.forceMono 0 3, Step.forceMono 0 6, Step.forceMono 0 11, Step.contraNM 3274 3]),
]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls0_cov : checkOrbitCoverage cls0_S cls0_a0 cls0_a1 cls0_a2 cls0_a3 cls0_o0 cls0_o1 cls0_o2 cls0_o3 cls0_aut cls0_wit (buildTreeFromList cls0_certs) = true := by rfl
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls0_ok : cls0_certs.all (fun ⟨m0, m1, m2, m3, tr⟩ =>
    decide (m0 < 32768 ∧ m1 < 32768 ∧ m2 < 32768) &&
    checkTrace (fastInitMask cls0_S (mkM m0 m1 m2 m3)) (fastInitForced (mkM m0 m1 m2 m3)) tr) = true := by rfl

end KrennGu.NoGo64

open KrennGu KrennGu.NoGo64 in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (mkS 0 0 0 0 0 0 u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False :=
  checkClass_sound W hW cls0_S v_of hpure cls0_a0 cls0_a1 cls0_a2 cls0_a3 cls0_o0 cls0_o1 cls0_o2 cls0_o3 cls0_aut cls0_wit cls0_certs cls0_cov cls0_ok
