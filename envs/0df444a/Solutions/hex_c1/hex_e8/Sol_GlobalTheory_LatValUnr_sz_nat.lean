-- Prove2me | solution 1 for GlobalTheory.LatValUnr.sz_nat
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:45:35.815023+00:00
-- url     : https://prove2.me/submissions/34f5d20a-ef1a-4d76-b483-dc49c89ff254

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
variable {l : ℕ} [hl : Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
theorem solution (n : ℕ) : Sz l lam 0 (n : ℂ) := by
  have hm : (n : ℂ) ∈ algebraicClosure ℚ ℂ := natCast_mem _ n
  refine ⟨hm, ?_⟩
  have e : (⟨(n : ℂ), hm⟩ : algebraicClosure ℚ ℂ) = (n : algebraicClosure ℚ ℂ) := by
    apply Subtype.ext; simp
  rw [e, map_natCast, Real.rpow_zero]
  exact IsUltrametricDist.norm_natCast_le_one ℂ_[l] n
