-- Prove2me | Theorems.hex_34.hex_03.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__k_6730313bde1e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__k_6730313bde1e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:36.783657+00:00
-- url     : https://prove2.me/theorems/34032cfd-ed0b-5f58-8387-74ade3cb2d48
-- title:
--   P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  k 6730313bde1e: P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  k 6730313bde1e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  k 6730313bde1e construction uses the P2 M Positivity Theory Siegel Weil Formula kunf Sec A is Compact std K  k 6730313bde1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKunfSecA.lean#L16-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKunfSecA.lean#L16-L63

import Definitions.hex_7b.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_TBlkEqTFMulProdTV
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_dd.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKunfSecA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.BRoad
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf PositivityTheory.SiegelWeilFormula.kunf.SecA
attribute [local instance] GlobalTheory.ThK.Dbl.St.ae_ring GlobalTheory.ThK.Dbl.St.ae_t2 GlobalTheory.ThK.Dbl.St.ae_smul
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__k_6730313bde1e (B : Base F E) (Y : Spc F E n) (hB : _root_.UpperTheory.TP.W.GoodK σ B) (b : GL (Fin n ⊕ Fin n) E)
    (K : Subgroup (G2 σ Y)) (hK : IsStdK (σ := σ) (Y := Y) B b K) : IsCompact (K : Set (G2 σ Y)) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«kunf».«SecA».«isCompact_stdK'_k» := P2M_PositivityTheory_SiegelWeilFormula_kunf_SecA_isCompact_stdK__k_6730313bde1e
