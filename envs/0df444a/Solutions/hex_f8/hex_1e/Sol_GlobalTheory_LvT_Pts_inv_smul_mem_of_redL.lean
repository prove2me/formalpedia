-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.inv_smul_mem_of_redL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:49.756485+00:00
-- url     : https://prove2.me/submissions/60b05c0a-069e-44e3-92c8-8876bcd2596e

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Theorems.hex_48.hex_7b.Thm_GlobalTheory_LvT_Pts_redL_spec
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_43.hex_4d.Thm_GlobalTheory_Mem_Col2_LevLaws_exists_mul_mem_span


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
theorem _root_.solution {T : ℕ} (h : Unif T P) {x : Fin n → E} (hx : x ∈ localization₂ P.asIdeal M) (h0 : redL M P x = 0) :
    (T : E)⁻¹ • x ∈ localization₂ P.asIdeal M := by
  obtain ⟨s, hs, hx⟩ := (memLoc P M _).1 hx
  have h1 := redL_spec hs hx
  rw [h0, smul_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at h1
  have h2 := Submodule.mem_map_of_mem (f := M.subtype) h1
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at h2
  obtain ⟨s0, hs0, hh⟩ := LevLaws.exists_mul_mem_span P h.mem h.nsq
  have key : ∀ y ∈ P.asIdeal • M, s0 • (T : E)⁻¹ • y ∈ M := by
    intro y hy
    refine Submodule.smul_induction_on hy (fun r hr z hz => ?_) (fun y z hy hz => ?_)
    · obtain ⟨t, ht⟩ := hh r hr
      rw [smul_comm, smul_smul s0, ht, mul_smul, ← algebraMap_smul E (T : 𝓞 E), map_natCast, inv_smul_smul₀ h.ne_zero]
      exact M.smul_mem _ hz
    · rw [smul_add, smul_add]; exact M.add_mem hy hz
  refine (memLoc P M _).2 ⟨s0 * s, mul_notMem hs0 hs, ?_⟩
  rw [mul_smul, smul_comm s]
  exact key _ h2
end GlobalTheory.LvT.Pts
