-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.redL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:15:56.49883+00:00
-- url     : https://prove2.me/submissions/4313d93f-ba29-4761-a609-707cc0e61e40

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_29.hex_8d.Thm_GlobalTheory_LvT_Pts_mk_smul_mk
import Theorems.hex_48.hex_7b.Thm_GlobalTheory_LvT_Pts_redL_spec
import Theorems.hex_21.hex_8a.Thm_GlobalTheory_LvT_Pts_redL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ}
variable {M : Submodule (𝓞 E) (Fin n → E)} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution (a : valO P) {x : Fin n → E} (hx : x ∈ localization₂ P.asIdeal M) :
    redL M P (a • x) = resP P a • redL M P x := by
  refine (show ∀ (r : 𝓞 E), ∀ x ∈ localization₂ P.asIdeal M,
    redL M P (r • x) = (Ideal.Quotient.mk P.asIdeal r : Res P) • redL M P x from ?_) |> fun H => ?_
  · obtain ⟨r, s, hs', h⟩ := (intAt_iff P _).2 a.2
    apply smul_right_injective _ (show (Ideal.Quotient.mk P.asIdeal s : Res P) ≠ 0 from mk_ne_zero hs')
    show (Ideal.Quotient.mk P.asIdeal s : Res P) • _ = (Ideal.Quotient.mk P.asIdeal s : Res P) • _
    rw [← H s _ ((locO P M).smul_mem a hx), smul_eq_of a h, H r x hx, smul_smul]
    congr 1
    exact (reduction_spec P hs' h).symm
  · intro r x hx
    obtain ⟨s, hs, hx⟩ := (memLoc P M _).1 hx
    refine redL_eq hs (by rw [smul_comm]; exact M.smul_mem _ hx) ?_
    rw [smul_comm, redL_spec hs hx, mk_smul_mk]
    congr 1
    exact Subtype.ext (smul_comm _ _ _)
end GlobalTheory.LvT.Pts
