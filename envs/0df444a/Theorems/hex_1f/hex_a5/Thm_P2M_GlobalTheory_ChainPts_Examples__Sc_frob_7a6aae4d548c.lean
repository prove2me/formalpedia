-- Prove2me | Theorems.hex_1f.hex_a5.Thm_P2M_GlobalTheory_ChainPts_Examples__Sc_frob_7a6aae4d548c
-- name    : P2M_GlobalTheory_ChainPts_Examples__Sc_frob_7a6aae4d548c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:32.202857+00:00
-- url     : https://prove2.me/theorems/1fa539d4-1187-5c7a-97e7-1599a6b8b2c2
-- title:
--   P2 M Global Theory Chain Pts Examples  Sc frob 7a6aae4d548c: P2 M Global Theory Chain Pts Examples  Sc frob 7a6aae4d548c
-- statement:
--   The P2 M Global Theory Chain Pts Examples  Sc frob 7a6aae4d548c construction uses the P2 M Global Theory Chain Pts Examples  Sc frob 7a6aae4d548c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L133-L136

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  (χ : Λ →+* ℤ)
variable {χ}
variable (p : ℕ) [Fact p.Prime]

theorem P2M_GlobalTheory_ChainPts_Examples__Sc_frob_7a6aae4d548c (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {M : AM B Λ} (hM : Sc χ M) : Sc χ (frobA p h M) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«Sc».«frob» := P2M_GlobalTheory_ChainPts_Examples__Sc_frob_7a6aae4d548c
