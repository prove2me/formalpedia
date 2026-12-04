-- Prove2me | Theorems.hex_0b.hex_08.Thm_GlobalTheory_OrdLoc_hl_basic
-- name    : GlobalTheory.OrdLoc.hl_basic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:43:42.512664+00:00
-- url     : https://prove2.me/theorems/0b081e5a-78ae-50e9-8526-6b443727738a
-- title:
--   Ord Loc: hl basic
-- statement:
--   The Ord Loc construction uses the hl basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/GaloisSubgroupLBasicProperties.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/GaloisSubgroupLBasicProperties.lean#L8-L22

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_21.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycInertia
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_GaloisSubgroupLBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc

theorem GlobalTheory.OrdLoc.hl_basic : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O), D.HL.Normal ∧ IsOpen (D.HL : Set (GQ l)) ∧ IsOpenEmbedding D.HL.subtype ∧ (∀ s ∈ D.HL, s ∈ Iq l → D.Ψ s = cycA l l O s ^ D.e) ∧ GlobalTheory.OrdLoc.IsInertiaInfiniteCyclotomic D (GlobalTheory.OrdLoc.s0 D) := by sorry
