-- Prove2me | solution 1 for GlobalTheory.HeckeCompl.hecke_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:56.257619+00:00
-- url     : https://prove2.me/submissions/8a403438-d955-47ae-9532-3be322194bdf

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExists
import Theorems.hex_94.hex_31.Thm_GlobalTheory_HeckeCompl_det_compl
import Theorems.hex_dd.hex_87.Thm_GlobalTheory_HeckeCompl_vec_upper
import Theorems.hex_20.hex_20.Thm_GlobalTheory_HeckeCompl_vec_lower
import Theorems.hex_3c.hex_f0.Thm_GlobalTheory_HeckeCompl_mt_inv_mul
import Theorems.hex_b9.hex_0a.Thm_GlobalTheory_HeckeCompl_fin_inv_mul
import Theorems.hex_e2.hex_87.Thm_GlobalTheory_HeckeCompl_idem_fin
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_LatDual_lamHat_selfDual_and_module
import Theorems.hex_90.hex_c9.Thm_GlobalTheory_SplitCentral_finMat_scalar
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeCompl
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt LamHat)
open Formalism.IndefR.Bridge (IsDC)
open scoped Matrix
variable {D : D7} {V : HSp D}
namespace GlobalTheory.HeckeCompl
theorem _root_.solution {e s : Formalism.L2.Theta.AE D} (he : e * e = e) {ϖ : D.host.E} (hs : e * s = e * incA D ϖ) {ζ α : GA D V}
    (hζ : mt V ζ = s • (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Theta.AE D))) {k : ℕ} (hk : k ≤ V.rank)
    (h : IsHeckeElt V e ϖ k α) (h0 : α⁻¹ * ζ ∈ GfC V) (h1 : SuppAt e V (α⁻¹ * ζ)) :
    IsHeckeElt V e ϖ (V.rank - k) (α⁻¹ * ζ) := by
  obtain ⟨-, -, h2, h3, u, u', hu, hu', h4, h5⟩ := h
  have hm := (GlobalTheory.LatDual.lamHat_selfDual_and_module V).2
  have hF := GlobalTheory.SplitCentral.finMat_scalar α⁻¹ ζ s hζ
  have hup : finPart D e * finPart D s = finPart D e * finPart D (incA D ϖ) := by
    rw [← RingHom.map_mul, hs, RingHom.map_mul]
  refine ⟨h0, h1, fun y hy => ?_, fun y hy => ⟨_, h2 y hy, ?_⟩, u', u, hu', hu, ?_, ?_⟩
  · obtain ⟨z, hz, hyz⟩ := h3 y hy
    rw [hF, vec_upper (fin_inv_mul α) hup hyz]
    exact hm _ (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (idem_fin he)) z hz
  · rw [hF]
    exact vec_lower (fin_inv_mul α) (idem_fin he) hup y
  · rw [mul_right_comm, h4]
  · have hd : (mt V α).det * (mt V α⁻¹).det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, mt_inv_mul, Matrix.det_one]
    rw [GlobalTheory.SplitCentral.hmul, hζ, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      mul_comm (mt V α⁻¹).det]
    exact det_compl hk hs hd h4 h5
end GlobalTheory.HeckeCompl
