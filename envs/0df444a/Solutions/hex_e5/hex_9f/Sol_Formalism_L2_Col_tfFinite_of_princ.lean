-- Prove2me | solution 1 for Formalism.L2.Col.tfFinite_of_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:18:39.800016+00:00
-- url     : https://prove2.me/submissions/bf9d388d-e53f-4118-9cd0-cf2853fd5b1a

import Definitions.hex_42.hex_22.Def_Formalism_LocalToGlobal_Columns_ChainFrmOk
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Theorems.hex_b7.hex_d2.Thm_Formalism_L2_Col_tfRed_eq
import Theorems.hex_f8.hex_bd.Thm_Formalism_L2_Col_tfFinite_quot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (N : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hN : 0 < N) (H : Subgroup ↥(GLint E n P)) (hH : ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) → g ∈ H) :
    Finite (↥(GLint E n P) ⧸ H) := by
  classical
  haveI := tfFinite_quot P N hN
  let q : Set.range (tfRed P N) → (↥(GLint E n P) ⧸ H) := fun v => QuotientGroup.mk v.2.choose
  refine Finite.of_surjective q ?_
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    refine ⟨⟨tfRed P N g, g, rfl⟩, ?_⟩
    show QuotientGroup.mk _ = QuotientGroup.mk g
    rw [QuotientGroup.eq]
    apply hH
    exact tfRed_eq P N (⟨tfRed P N g, g, rfl⟩ : Set.range (tfRed P N)).2.choose_spec
end Formalism.L2.Col
