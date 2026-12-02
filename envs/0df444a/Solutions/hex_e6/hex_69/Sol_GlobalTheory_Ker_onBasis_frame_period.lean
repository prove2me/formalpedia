-- Prove2me | solution 1 for GlobalTheory.Ker.onBasis_frame_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:32.067378+00:00
-- url     : https://prove2.me/submissions/61aad08b-cbe6-45fb-a478-c7f2898ac7d2

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Theorems.hex_d7.hex_8b.Thm_GlobalTheory_Ker_ONBasis_isCartanInv
import Theorems.hex_4a.hex_6f.Thm_GlobalTheory_Ker_ONBasis_sgnM_sq
import Theorems.hex_15.hex_89.Thm_GlobalTheory_Ker_ONBasis_sgnM_herm
import Theorems.hex_86.hex_41.Thm_GlobalTheory_Ker_ONBasis_mem_dom
import Theorems.hex_c2.hex_06.Thm_GlobalTheory_Ker_ONBasis_isONFr_xB
import Theorems.hex_22.hex_55.Thm_GlobalTheory_Ker_ONBasis_exists_isB
import Theorems.hex_3d.hex_b6.Thm_GlobalTheory_Ker_ONBasis_zR_cplxO
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_Ker_ONBasis_zR_unitMap
import Theorems.hex_eb.hex_88.Thm_GlobalTheory_Ker_ONBasis_isB_mvB
import Theorems.hex_0c.hex_01.Thm_GlobalTheory_Ker_ONBasis_mvB_mul
import Theorems.hex_22.hex_2f.Thm_GlobalTheory_Ker_ONBasis_mvB_fin
import Theorems.hex_88.hex_f0.Thm_GlobalTheory_Ker_ONBasis_sB_mvB
import Theorems.hex_76.hex_c5.Thm_GlobalTheory_Ker_ONBasis_xB_mvB
import Theorems.hex_48.hex_12.Thm_GlobalTheory_Ker_ONBasis_xB_rat
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_Ker_ONBasis_isONBasis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate ComplexOrder Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.Ker.ONBasis
namespace GlobalTheory.Ker
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), (∃ B, C.IsB B) ∧ ∀ B, C.IsB B → IsONFr C.X (C.xB B) ∧ C.xB B ∈ C.X.dom ∧ (∀ τ, IsCartanInv (gramAt D T τ) (C.sB B τ) ∧ IsONBasis (gramAt D T τ) (C.sB B τ) (B τ) C.X.p0) ∧ (∀ (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ), zR C.X C.idx (C.xB B) (Pi.single (C.m.e τ) (fun k a => conj ((cplxO 1 (C.sB B τ) z) a k)) : WR C.X S.rank) = I • zR C.X C.idx (C.xB B) (Pi.single (C.m.e τ) (fun k a => conj (z a k)) : WR C.X S.rank)) ∧ (∀ (τ : D.what₂.Tau) (i : Fin T.rank) (j : Fin S.rank), zR C.X C.idx (C.xB B) (Pi.single (C.m.e τ) (fun k a => conj ((unitMap 1 (B τ) i j) a k)) : WR C.X S.rank) = letterDir C.X C.hr C.idx (C.m.e τ, (rowIdx C.hr).symm i, j)) ∧ ∀ g : GA D T, C.IsB (C.mvB g B) ∧ (∀ g', C.mvB (g' * g) B = C.mvB g' (C.mvB g B)) ∧ (g ∈ GfC T → C.mvB g B = B) ∧ (∀ τ, C.sB (C.mvB g B) τ * compAt C.θ τ (mt T g) = compAt C.θ τ (mt T g) * C.sB B τ) ∧ C.xB (C.mvB g B) = C.X.lmulC (fun σ => (compAt C.θ (C.m.e.symm σ) (mt T g)).map conj) (C.xB B) ∧ ∀ ga, IsRatOf T ga g → C.xB (C.mvB g B) = lact ga (C.xB B) := by
  intro D S T C
  refine ⟨exists_isB C, fun B hB => ⟨isONFr_xB C hB, mem_dom C.X (isONFr_xB C hB),
    fun τ => ⟨isCartanInv (sgnM_sq C.X) (sgnM_herm C.X) (hB τ), isONBasis C hB τ⟩,
    fun τ z => zR_cplxO C hB τ z, fun τ i j => zR_unitMap C hB τ i j,
    fun g => ⟨isB_mvB C hB g, fun g' => mvB_mul C B g g', fun hg => mvB_fin C B hg,
      fun τ => sB_mvB C hB g τ, xB_mvB C B g, fun ga h => xB_rat C B h⟩⟩⟩
end GlobalTheory.Ker
