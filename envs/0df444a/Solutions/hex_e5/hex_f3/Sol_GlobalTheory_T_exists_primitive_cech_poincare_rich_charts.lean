-- Prove2me | solution 1 for GlobalTheory.T.exists_primitive_cech_poincare_rich_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:33:49.269614+00:00
-- url     : https://prove2.me/submissions/a0f2386e-ecdc-44ca-aafa-c7fb4773a0cf

import Mathlib
import Definitions.hex_06.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveCechPoincareRichCharts
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_c0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveCechPoincareRichChartsStatement
import Theorems.hex_00.hex_7a.Thm_GlobalTheory_AnPer_Charts_exists_primitive_of_rich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → K.Based → ∀ (a : ∀ k k', K.le 0 k' k → Hol (K.W k')) (ω : ∀ k, Fin g → Hol (K.W k)), (∀ k k' k'' (e : K.le 0 k' k) (e' : K.le 0 k'' k') (e'' : K.le 0 k'' k), a k k'' e'' = sh e' (a k k' e) + a k' k'' e') → (∀ k i j, dw i (ω k j) = dw j (ω k i)) → (∀ k k' (e : K.le 0 k' k) i, ω k' i - sh e (ω k i) = dw i (a k k' e)) → ∃ G : ∀ k, Hol (K.W k), (∀ k i, dw i (G k) = ω k i) ∧ ∀ k k' (e : K.le 0 k' k), a k k' e = G k' - sh e (G k) := by
  first | exact @GlobalTheory.AnPer.Charts.exists_primitive_of_rich | exact GlobalTheory.AnPer.Charts.exists_primitive_of_rich | (intros; apply GlobalTheory.AnPer.Charts.exists_primitive_of_rich <;> assumption)
end _root_.GlobalTheory.T
