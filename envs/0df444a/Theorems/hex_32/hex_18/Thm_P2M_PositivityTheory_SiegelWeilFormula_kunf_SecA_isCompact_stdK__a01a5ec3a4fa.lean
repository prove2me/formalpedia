-- Prove2me | Theorems.hex_32.hex_18.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__a01a5ec3a4fa
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__a01a5ec3a4fa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:23:36.139142+00:00
-- url     : https://prove2.me/theorems/3218f4ab-e1b9-5f90-8a13-73739e2eb21e
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  a01a5ec3a4fa: P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  a01a5ec3a4fa
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  a01a5ec3a4fa construction uses the P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  a01a5ec3a4fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/TBlkEqTFMulProdTV.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/TBlkEqTFMulProdTV.lean#L18-L65

import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_19.hex_99.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_CompactStandardSubgroup_KCptPf
import Definitions.hex_7b.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_TBlkEqTFMulProdTV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.BRoad
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf PositivityTheory.SiegelWeilFormula.kunf.SecA
attribute [local instance] GlobalTheory.ThK.Dbl.St.ae_ring GlobalTheory.ThK.Dbl.St.ae_t2 GlobalTheory.ThK.Dbl.St.ae_smul
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__a01a5ec3a4fa (B : Base F E) (Y : Spc F E n) (hB : B.IsGood σ) (b : GL (Fin n ⊕ Fin n) E)
    (K : Subgroup (G2 σ Y)) (hK : IsStdK (σ := σ) (Y := Y) B b K) : IsCompact (K : Set (G2 σ Y)) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kunf».«SecA».«isCompact_stdK'» := P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__a01a5ec3a4fa
