-- Prove2me | Theorems.hex_48.hex_18.Thm_GlobalTheory_BlowOpen_exists_specializes_of_dense
-- name    : GlobalTheory.BlowOpen.exists_specializes_of_dense
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:09:29.501975+00:00
-- url     : https://prove2.me/theorems/4818dc2b-0171-5594-a49c-62187ddea550
-- title:
--   Blow Open: exists specializes of dense
-- statement:
--   The Blow Open construction uses the exists specializes of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalizationBlowupIsIsoDense.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalizationBlowupIsIsoDense.lean#L11-L36

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_26.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalizationBlowupIsIsoDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.BlowOpen

theorem GlobalTheory.BlowOpen.exists_specializes_of_dense {X : Type} [TopologicalSpace X] [QuasiSober X] [NoetherianSpace X] (S : Set X)
    (hSo : IsOpen S) (hSd : Dense S) (x : X) : ∃ w ∈ S, w ⤳ x := by sorry
