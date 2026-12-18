-- Prove2me | Theorems.hex_30.hex_10.Thm_GlobalTheory_OmegaHT_RankForms_exists_comb_of_dvd
-- name    : GlobalTheory.OmegaHT.RankForms.exists_comb_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:52.07251+00:00
-- url     : https://prove2.me/theorems/30109b48-1c13-5979-9227-fcd493127383
-- title:
--   Rank Forms: exists comb of dvd
-- statement:
--   The Rank Forms construction uses the exists comb of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBasisStatement.lean#L48-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaBasisStatement.lean#L48-L70

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_e4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelNonvanishingWeights
import Definitions.hex_bc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.RankForms
open GlobalTheory.Cartier GlobalTheory.VB
open GlobalTheory.TrueGeo.SmallSec (fnMap)

theorem GlobalTheory.OmegaHT.RankForms.exists_comb_of_dvd {A : Type} [CommRing A] [IsDomain A] {g n : ℕ} {η : Fin n → Fin g → A} {J : Fin g → Fin n}
    (hJ : rowMinor η J ≠ 0) (hd : ∀ K, rowMinor η J ∣ rowMinor η K) (j : Fin n) :
    ∃ N : Fin g → A, ∀ i, η j i = ∑ l, N l * η (J l) i := by sorry
