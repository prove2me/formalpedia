-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.kappa_revCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:28.896154+00:00
-- url     : https://prove2.me/submissions/5f8d89a7-3598-45ce-9de1-b6f54ce50eb7

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_0c.hex_bc.Thm_GlobalTheory_CompanionTheory_SatakeStable_revCompl_revCompl
import Theorems.hex_7f.hex_dc.Thm_GlobalTheory_CompanionTheory_SatakeStable_card_pairs_le
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (S : Finset (Fin n)) : kappa F (revCompl S) = kappa F S := by
  have h1 := card_pairs_le S
  have h2 := card_pairs_le (revCompl S)
  rw [revCompl_revCompl] at h2
  have hc : Fintype.card (Pairs (revCompl S)) = Fintype.card (Pairs S) := le_antisymm h2 h1
  unfold kappa
  exact (Nat.card_congr ((Fintype.equivOfCardEq hc).arrowCongr (Equiv.refl _)))
end GlobalTheory.CompanionTheory.SatakeStable
