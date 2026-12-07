-- Prove2me | Theorems.hex_18.hex_e8.Thm_GlobalTheory_DblKInfFin_pol_kfin
-- name    : GlobalTheory.DblKInfFin.pol_kfin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:42.045705+00:00
-- url     : https://prove2.me/theorems/18e8d983-1a4c-5874-bd2c-6e40dcdc920d
-- title:
--   Dbl KInf Fin: pol kfin
-- statement:
--   The Dbl KInf Fin construction uses the pol kfin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingOrbit.lean#L168-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairUnfoldingOrbit.lean#L168-L218

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_75.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceStableArchimedeanMaximalCompa
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPair
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperator
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbit
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKInfFin
open GlobalTheory.ThK.EvAt0.PolD Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.KInfPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.DblKInfFin.pol_kfin {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
    (hw : M.IsWeil ψ χX χW om) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    (h0 : FiniteDimensional ℂ (GlobalTheory.FockKFin.vacSp M τ)) (f : SInf F (Fin n × Fin d)) (hf : f ∈ M.Pol ψ τ)
    (g : (Fin n × Fin d → Af F) → ℂ) (hg : g ∈ SB (Fin n × Fin d → Af F)) :
    FiniteDimensional ℂ (Submodule.span ℂ {Ψ | ∃ a ∈ KInf σ W τ, Ψ = om (1, a) (pureA F f g)}) := by sorry
