-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.LF.lfDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:30.116116+00:00
-- url     : https://prove2.me/submissions/e7cae24c-bdaf-4715-9f1c-72b740a616db

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
import Theorems.hex_10.hex_7e.Thm_PositivityTheory_RgUd_Prod_LF_lfin_of_quot
import Theorems.hex_63.hex_7d.Thm_PositivityTheory_RgUd_Prod_LF_lfin_self
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_60.hex_16.Thm_GlobalTheory_CompanionTheory_BZMirDer_twKer_resM_derUnipM
import Theorems.hex_2d.hex_b5.Thm_GlobalTheory_CompanionTheory_BZMirJac_iotaM_eq_emb
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZMirJac_iterPhi_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.LF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k)
namespace PositivityTheory.RgUd.Prod.LF
theorem _root_.solution : LFDeriv k := by
  intro ψ _ n j π _ hA
  cases j with
  | zero => exact lfin_self π hA
  | succ j =>
    intro a
    obtain ⟨p, hp, hpk, hpi⟩ := GlobalTheory.CompanionTheory.BZMirJac.iterPhi_quotient ψ n j (resM k π.ρ)
    refine lfin_of_quot (rfl : n + (j + 1) = n + j + 1) ψ π.ρ hA (deriv k ψ j π.ρ) p hp ?_ ?_ a
    · intro w hw
      have hw' : w ∈ LinearMap.ker p := by
        rw [hpk, GlobalTheory.CompanionTheory.BZMirDer.twKer_resM_derUnipM]
        exact hw
      exact hw'
    · intro g v
      rw [← GlobalTheory.CompanionTheory.BZMirJac.iotaM_eq_emb]
      exact hpi g v
end PositivityTheory.RgUd.Prod.LF
