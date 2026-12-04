-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.InducedTensorMap.lev_mul_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:03:08.644484+00:00
-- url     : https://prove2.me/submissions/e2312853-7eef-48fa-b73c-0d3ef7146e33

import Definitions.hex_09.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapA
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Theorems.hex_e5.hex_f5.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_unip_zero
import Theorems.hex_9d.hex_36.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_lev_mul_unip
import Theorems.hex_29.hex_54.Thm_GlobalTheory_CompanionTheory_CTFin_IwaAd_map_unip
import Theorems.hex_98.hex_51.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL
import Theorems.hex_be.hex_04.Thm_GlobalTheory_CuspRep_JointCont_map_unip
import Theorems.hex_43.hex_56.Thm_GlobalTheory_HeightCounting_Blocks_FrobFam_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8a.hex_7a.Thm_GlobalTheory_RowPar_FrobFam_congr
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
open B
namespace PositivityTheory.Rg.Rs.InducedTensorMap
theorem _root_.solution (m : GA E r × GA E s) (u : BlockIx (r + s) r → Cinf E) (b₁ : GL (Fin r) (Cinf E))
    (b₂ : GL (Fin s) (Cinf E)) (κ : Kinf E (r + s)) :
    ∃ v : BlockIx (r + s) r → Ad E, lev (Ad E) r s m * infGL E (r + s) (unip u * lev (Cinf E) r s (b₁, b₂) * Unitary.toUnits κ) =
      unip v * lev (Ad E) r s (m.1 * infGL E r b₁, m.2 * infGL E s b₂) * cf (r + s) κ 1 := by
  have e : infGL E (r + s) (unip u) = unip fun p => sInf E (u p) := by
    refine ga_ext ?_ ?_
    · rw [pInf_infGL, GlobalTheory.CompanionTheory.CTFin.IwaAd.map_unip]
      congr 1
      funext p
      exact ((infEq E).symm_apply_apply _).symm
    · rw [pFin_infGL, GlobalTheory.CompanionTheory.CTFin.IwaAd.map_unip]
      exact unip_zero.symm
  obtain ⟨v, hv⟩ := lev_mul_unip m fun p => sInf E (u p)
  refine ⟨v, ?_⟩
  rw [map_mul, map_mul, e, ← GlobalTheory.CompanionTheory.CTFin.Slice1.lev_infGL, ← mul_assoc, ← mul_assoc, hv, cf, map_one, mul_one, mul_assoc (unip v),
    ← map_mul]
  rfl
end PositivityTheory.Rg.Rs.InducedTensorMap
