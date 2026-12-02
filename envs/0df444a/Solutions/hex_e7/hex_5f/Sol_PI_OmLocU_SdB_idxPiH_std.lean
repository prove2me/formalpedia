-- Prove2me | solution 1 for PI.OmLocU.SdB.idxPiH_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:25:25.916721+00:00
-- url     : https://prove2.me/submissions/61769d1d-1f61-437f-8c78-525ac908b0ba

import Mathlib
import Definitions.hex_97.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_HermitianBasisBelowSecond
import Definitions.hex_cb.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRSmulF
import Theorems.hex_1a.hex_21.Thm_PI_OmLocU_SdB_oEv_basis2
import Theorems.hex_1c.hex_13.Thm_PI_OmLocU_SdB_hb_li
import Theorems.hex_b3.hex_92.Thm_PI_OmLocU_SdB_hb_mem
import Theorems.hex_ed.hex_b1.Thm_PI_OmLocU_SdB_b_sig_sig
import Theorems.hex_76.hex_b3.Thm_PI_OmLocU_SdB_genIdx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.SdB
theorem _root_.solution (a : ℕ) (hS : StdHyp σ J ψ) : IdxPiH σ v a := by
  intro _ ϖ hϖ
  have hcm := hS.1
  obtain ⟨β, hli, hβ⟩ := oEv_basis2 v hcm.2.2.1
  rw [genIdx v (HO σ v a) (hb σ v (b_sig_sig σ hcm) β) (hb_li σ v (b_sig_sig σ hcm) β hli)
    (hb_mem σ v hcm β hβ) ϖ hϖ, qv, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring
end PI.OmLocU.SdB
