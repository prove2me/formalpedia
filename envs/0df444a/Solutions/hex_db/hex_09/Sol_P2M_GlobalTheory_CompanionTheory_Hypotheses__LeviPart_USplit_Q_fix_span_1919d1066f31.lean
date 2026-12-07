-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_span_1919d1066f31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:59.859243+00:00
-- url     : https://prove2.me/submissions/9657e8d5-b4ec-488f-b3d4-9f1f6192df69

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_af.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_proj_mul_X_63292639c5b5
import Theorems.hex_49.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_proj_mul_Y_e2fa464bc2a9
import Theorems.hex_5a.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_mulVec_col_cd2369aefed7
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (I : Set (Fin r))
    {y : Fin n → AF F ⊗[F] E} (hy : y ∈ colSpan F X I ⊔ colSpan F Y I) :
    adMat F (P σ J X Y I) *ᵥ y = y := by
  let S : Submodule (AF F ⊗[F] E) (Fin n → AF F ⊗[F] E) :=
    LinearMap.eqLocus (adMat F (P σ J X Y I)).mulVecLin LinearMap.id
  have hle : colSpan F X I ⊔ colSpan F Y I ≤ S := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, hi, rfl⟩
      exact Q_mulVec_col hCM hJ hW I (proj_mul_X hCM hJ hW I) hi
    · rintro _ ⟨i, hi, rfl⟩
      exact Q_mulVec_col hCM hJ hW I (proj_mul_Y hW I) hi
  exact hle hy
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
