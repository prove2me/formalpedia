-- Prove2me | solution 1 for GlobalTheory.BotPairSmall.CvEig.om_unitVec_eig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:51:53.157231+00:00
-- url     : https://prove2.me/submissions/f8731382-4e36-4990-b03d-9156cf834197

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_96.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMovesOfSelfDual
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_f4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaNormBoundHypothesesSatisfiedStatement
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilSkewIdealLatticeUnitVectorUnimodularEigen
import Theorems.hex_26.hex_f8.Thm_GlobalTheory_BotPairSmall_CvEig_moves_int_mul
import Theorems.hex_03.hex_30.Thm_GlobalTheory_BotPairSmall_CvEig_norm_eq_one_of_modulusOneAll
import Theorems.hex_5b.hex_a6.Thm_GlobalTheory_BotPairSmall_conj_smul_ne_bot
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_5f.hex_48.Thm_GlobalTheory_NormSum_VacMove_moves_mul_int
import Theorems.hex_f1.hex_87.Thm_GlobalTheory_NormSum_VacMove_moves_one
import Theorems.hex_ee.hex_15.Thm_GlobalTheory_NormSum_VacMove_vac_TT
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_NormSum_vacuum_under_adelic_pair
import Theorems.hex_37.hex_09.Thm_GlobalTheory_T_cmThetaNormBoundHypotheses_satisfied
import Theorems.hex_55.hex_ee.Thm_GlobalTheory_T_exists_splitSupported_unitary_moving_to_selfDualSkewLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.CvEig
theorem solution : ∀ (D : D7) (δ t0 : ℂ) (hc : Crv D ⊤ δ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D ⊤ δ) t0) (a d : ℕ) (hd : Even d) (e0 : VC D a d → ℂ) (hv : oddE0 D ⊤ δ t0 a d e0) (W : WeilO D ⊤ δ a d e0) (hep : W.ep = 1) (hep' : W.ep' = 1) (𝔪 : Ideal (𝓞 D.host.E)) (hm : 𝔪 ≠ ⊥) (hcop : 𝔪 ⊔ D.host.conj • 𝔪 = ⊤) (hcond : ∀ u : (AE D)ˣ, IntU D u → (u : AE D) - 1 ∈ hatId D (𝔪 * D.host.conj • 𝔪) → W.chV'.f u = 1) (o : ℕ) (ho : o + a = d), ∀ g ∈ intG D a, ∀ g' ∈ intG D d, ∃ c : ℂ, ‖c‖ = 1 ∧ W.Om g g' (Iop D (tor0 D ⊤ δ) (La0 D (tor0 D ⊤ δ) a d) (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D (D.host.conj • 𝔪) d)) e0) = c • (Iop D (tor0 D ⊤ δ) (La0 D (tor0 D ⊤ δ) a d) (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D (D.host.conj • 𝔪) d)) e0) := by
  intro D δ t0 hc ht a d hd e0 hv W hep hep' 𝔪 hm hcop hcond o ho g hg g' hg'
  have h1 := (GlobalTheory.InducedType.induced_type D).1
  have he := hv.1
  have hT := VacMove.vac_TT h1 hc he
  have hI : Inp D := GlobalTheory.T.cmThetaNormBoundHypotheses_satisfied D
  have hev : Even (a * d) := hd.mul_left a
  have hcc : D.host.conj • D.host.conj • 𝔪 = 𝔪 := by
    have h2 : D.host.conj * D.host.conj = 1 := AlgEquiv.ext fun x => VacMove.conj_conj D x
    rw [smul_smul, h2, one_smul]
  have hcop' : IsCoprime (D.host.conj • 𝔪) (D.host.conj • D.host.conj • 𝔪) := by
    rw [hcc, Ideal.isCoprime_iff_sup_eq, sup_comm]; exact hcop
  obtain ⟨h, -, -, hmv, -, -⟩ := GlobalTheory.T.exists_splitSupported_unitary_moving_to_selfDualSkewLattice D (D.host.conj • 𝔪) (GlobalTheory.BotPairSmall.conj_smul_ne_bot D hm) hcop' d
  obtain ⟨c1, hc1, he1, -⟩ := GlobalTheory.NormSum.vacuum_under_adelic_pair D hI ⊤ δ hc a d hev e0 he W 1 h (stdL D a)
    (skewLat D (D.host.conj • 𝔪) d) (VacMove.moves_one D a) hmv
  have hg1 : Moves D (g : GL (Fin a) (AE D)) (stdL D a) := by
    simpa using VacMove.moves_mul_int hg (VacMove.moves_one D a)
  have hmv2 := moves_int_mul (D.host.conj • 𝔪) hmv hg'
  obtain ⟨c2, hc2, he2, -⟩ := GlobalTheory.NormSum.vacuum_under_adelic_pair D hI ⊤ δ hc a d hev e0 he W g (g' * h) (stdL D a)
    (skewLat D (D.host.conj • 𝔪) d) hg1 hmv2
  have n1 := norm_eq_one_of_modulusOneAll hc1
  have n2 := norm_eq_one_of_modulusOneAll hc2
  have c1ne : c1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at n1; exact zero_ne_one n1
  set F := Iop D (tor0 D ⊤ δ) (La0 D (tor0 D ⊤ δ) a d) (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D (D.host.conj • 𝔪) d)) e0
    with hF
  have hF1 : F = c1⁻¹ • W.Om 1 h e0 := by
    rw [he1]; funext z; simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ c1ne, one_mul]
  refine ⟨c1⁻¹ * c2, by rw [norm_mul, norm_inv, n1, n2]; norm_num, ?_⟩
  have hm2 := W.mul g 1 g' h e0 hT
  rw [mul_one] at hm2
  conv_lhs => rw [hF1, W.smul _ _ _ _ (W.maps 1 h e0 hT), ← hm2, he2]
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
