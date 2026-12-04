-- Prove2me | Theorems.hex_06.hex_8b.Thm_GlobalTheory_KerT_PStd_norm_le_one_iff
-- name    : GlobalTheory.KerT.PStd.norm_le_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:23:52.313571+00:00
-- url     : https://prove2.me/theorems/068b83b8-359a-5b14-9c35-0adcb1d14a35
-- title:
--   PStd: norm le one iff
-- statement:
--   The PStd construction uses the norm le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L39-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulEqOfUnif.lean#L39-L65

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPDelAtrEqLocPNabAtr
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_f5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubHalfRankInt
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_b1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulEqOfUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.PStd
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis admitted InClosure extLat ptTable detFac)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (InIntClosure Induces adj suppP StdAtT)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (UnramOver StdOver)
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.KerT.PStd.norm_le_one_iff {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ_[p]) (w : HeightOneSpectrum (𝓞 K))
    (hw : ∀ y : 𝓞 K, y ∈ w.asIdeal ↔ ‖ι (y : K)‖ < 1) (x : K) :
    NormedField.valuation (K := ℂ_[p]) (ι x) ≤ 1 ↔ w.valuation K x ≤ 1 := by sorry
