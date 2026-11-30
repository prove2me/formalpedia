-- Prove2me | Theorems.hex_47.hex_f0.Thm_GlobalTheory_ThK_Dbl_hchar_eq_one
-- name    : GlobalTheory.ThK.Dbl.hchar_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:37:45.448069+00:00
-- url     : https://prove2.me/theorems/47f0a122-c636-52a4-96c2-b7117016e907
-- title:
--   Dbl: hchar eq one
-- statement:
--   The Dbl construction uses the hchar eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ConstHecke.lean#L31-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ConstHecke.lean#L31-L80

import Mathlib
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLEntireAndNonzeroAtOne
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_59.hex_bc.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_ExistsPrimeAbsNormOfHasDirichletDensity
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Host (HChar)
open GlobalTheory.CMVal (eulerFactor)
open Neutral.B1 (Ideles diagUnits localIdele)
open ReciprocityTheory.Neutral.Bridge
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.ThK.Dbl.hchar_eq_one (H : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne) (χ : HChar K) (hu : χ.IsUnitary)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (h : ∀ w ∉ S, (Ideal.absNorm w.asIdeal).Prime → ∀ x, χ.loc w x = 1) : χ = 1 := by sorry
