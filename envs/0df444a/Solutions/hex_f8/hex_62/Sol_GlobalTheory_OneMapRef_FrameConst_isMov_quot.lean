-- Prove2me | solution 1 for GlobalTheory.OneMapRef.FrameConst.isMov_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:57:16.833197+00:00
-- url     : https://prove2.me/submissions/edb39c37-ed97-410b-9e84-67f2ef32725c

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplittingStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstOrtho
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPointMovesAdelicThetaByDetCharacterStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormGaloisEquivariance
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormScalarExtension
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_OneMapRef_FrameConst_fmt_mul
import Theorems.hex_b7.hex_23.Thm_GlobalTheory_OneMapRef_FrameConst_fmt_real
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.FrameConst
variable {D : D7} {S T : HSp D} {r : ℕ}
namespace GlobalTheory.OneMapRef.FrameConst
theorem _root_.solution {g g' a : GA D T} (ha : a ∈ GinfC T) {L L' : Lt D.host.E T.rank}
    (h : GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T g) L L') (h' : GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T g') L L') :
    GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T ((a * g)⁻¹ * g')) L L := by
  have e1 : GlobalTheory.Ker.fmt T g⁻¹ * GlobalTheory.Ker.fmt T g = 1 := by rw [← fmt_mul, inv_mul_cancel, fmt_real (one_mem _)]
  intro u
  rw [_root_.mul_inv_rev, fmt_mul, fmt_mul, fmt_real (inv_mem ha), mul_one]
  constructor
  · intro hu
    obtain ⟨u₀, h0, e⟩ := (h' _).1 ((h _).2 ⟨u, hu, rfl⟩)
    refine ⟨u₀, h0, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← e, Matrix.mulVec_mulVec, e1, Matrix.one_mulVec]
  · rintro ⟨u₀, h0, rfl⟩
    obtain ⟨u₁, h1, e⟩ := (h _).1 ((h' _).2 ⟨u₀, h0, rfl⟩)
    rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec, e1, Matrix.one_mulVec]
    exact h1
end GlobalTheory.OneMapRef.FrameConst
