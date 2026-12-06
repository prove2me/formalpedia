-- Prove2me | Theorems.hex_2f.hex_22.Thm_GlobalTheory_CharMinor_colength_bound
-- name    : GlobalTheory.CharMinor.colength_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:13:29.961502+00:00
-- url     : https://prove2.me/theorems/2f2255af-1076-5893-aa0a-053998657d7c
-- title:
--   Char Minor: colength bound
-- statement:
--   The Char Minor construction uses the colength bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCharactersBoundedMinorEigenspace.lean#L82-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCharactersBoundedMinorEigenspace.lean#L82-L151

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_f8.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextChangeSecondFactor
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRing
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Definitions.hex_7e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationIntegersPadicComplete
import Definitions.hex_6d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyUniformisedFormalChartAlgebraicPoint
import Definitions.hex_70.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPlaceUOfFrobeniusOrbit
import Definitions.hex_4f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersBoundedMinorEigenspace
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.CharMinor
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.CharDepth IsLocalRing
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

theorem GlobalTheory.CharMinor.colength_bound (p : ℕ) [Fact p.Prime] (hU : UpFSt p) (hp2 : p ≠ 2) (E : Type) [Field E] [NumberField E]
    [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) :
    letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y)
    (X : ValExt T p), y.IsAlg → ¬ (p : ℤ) ∣ NumberField.discr E →
    ∀ (d : ℕ) [NeZero d] (tau : ZMod d → (E →+* ℂ)), Function.Injective tau →
    (∀ s x, X.v (X.ιF (io (embK c (tau (s + 1)) x)) - X.ιF (io (embK c (tau s) x)) ^ p) < 1) →
    ∀ s : ZMod d, ∃ xs : NNReal, HasAF X.v (fun i => MvPowerSeries.map X.ι (Ch.FT i))
      (fun (i : Fin (Dw.mult (tau s))) j => X.ι (Ch.uvecT ⟨tau s, i⟩ j)) xs ∧
      (X.v (p : X.C) : ℝ) ^ (∑' i : ℕ, ((p : ℝ) ^ (-((i : ℝ) + 1))) *
        (Dw.mult (ComplexEmbedding.conjugate (tau (s + ((i + 1 : ℕ) : ZMod d)))) : ℝ)) ≤ xs := by sorry
