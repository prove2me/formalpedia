-- Prove2me | Theorems.hex_30.hex_9d.Thm_GlobalTheory_ArchRatComp_compAt_mt_eq_map_inv
-- name    : GlobalTheory.ArchRatComp.compAt_mt_eq_map_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:23:36.900273+00:00
-- url     : https://prove2.me/theorems/309de8eb-96ff-5f77-bde1-30e7b8f402b0
-- title:
--   Arch Rat Comp: comp At mt eq map inv
-- statement:
--   The Arch Rat Comp construction uses the comp At mt eq map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealComponentEqConjInverseRationalMatrix.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RealComponentEqConjInverseRationalMatrix.lean#L20-L36

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_9f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfRowDeg
import Definitions.hex_b5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealComponentEqConjInverseRationalMatrix
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
open GlobalTheory GlobalTheory.ArchRatComp

theorem GlobalTheory.ArchRatComp.compAt_mt_eq_map_inv : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (γ a : GA D V) (γ' : GL (Fin V.rank) D.host.E),
    γ ∈ GQ V → GlobalTheory.Member.IsRat V γ γ' → a ∈ GinfC V → γ * a ∈ GfC V → ∀ τ : D.what₂.Tau, ∃ σ : D.host.E →+* ℂ,
      Formalism.IndefR.Datum.compAt θ τ (Formalism.L2.Theta.mt V a) = ((γ'⁻¹ : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map σ := by sorry
