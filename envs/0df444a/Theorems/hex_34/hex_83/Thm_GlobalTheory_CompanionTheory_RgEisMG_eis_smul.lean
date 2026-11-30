-- Prove2me | Theorems.hex_34.hex_83.Thm_GlobalTheory_CompanionTheory_RgEisMG_eis_smul
-- name    : GlobalTheory.CompanionTheory.RgEisMG.eis_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:30.919428+00:00
-- url     : https://prove2.me/theorems/3483146c-9588-5e8b-bb7a-27f035e9c6f9
-- title:
--   Rg Eis MG: eis smul
-- statement:
--   The Rg Eis MG construction uses the eis smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MasterIdentity.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MasterIdentity.lean#L31-L36

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_21.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MasterIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisMG
open MeasureTheory Topology
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.CompanionTheory.RgEisMG.eis_smul (Γ K P : Subgroup G) (c : G → ℂ) (ρ : K →* (W →L[ℂ] W)) (Λ : G → ℂ) (g : G)
    (t : ℂ) (w : W) : eis Γ K P c ρ Λ g (t • w) = t • eis Γ K P c ρ Λ g w := by sorry
