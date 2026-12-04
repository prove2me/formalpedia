-- Prove2me | Theorems.hex_40.hex_80.Thm_GlobalTheory_AdTh_SourceBasis_omO_cplx
-- name    : GlobalTheory.AdTh.SourceBasis.omO_cplx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:36.43788+00:00
-- url     : https://prove2.me/theorems/4080a627-590c-5aec-a1ad-7a5f96dc439d
-- title:
--   Source Basis: om O cplx
-- statement:
--   The Source Basis construction uses the om O cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L129-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PureTensorOMulSource.lean#L129-L149

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergDerivativeThetaFunctionLaws
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLaws
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealSmulSplit
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SourceBasis
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
local notation "dR" => Formalism.IndefR.Datum.dRho (heisO ψ S T) θ

theorem GlobalTheory.AdTh.SourceBasis.omO_cplx {s : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ}
    (hs : ∀ τ, (s τ)ᴴ * gramAt D T τ = gramAt D T τ * s τ) (τ τ' : D.what₂.Tau)
    (x y : Matrix (Fin T.rank) (Fin S.rank) ℂ) :
    omO S T (Pi.single τ (cplxO 1 (s τ) x) : D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ)
        (Pi.single τ' y : D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ) =
      -omO S T (Pi.single τ x : D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ)
        (Pi.single τ' (cplxO 1 (s τ') y) : D.what₂.Tau → Matrix (Fin T.rank) (Fin S.rank) ℂ) := by sorry
