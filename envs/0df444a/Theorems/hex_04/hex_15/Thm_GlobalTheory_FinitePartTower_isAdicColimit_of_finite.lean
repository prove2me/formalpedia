-- Prove2me | Theorems.hex_04.hex_15.Thm_GlobalTheory_FinitePartTower_isAdicColimit_of_finite
-- name    : GlobalTheory.FinitePartTower.isAdicColimit_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:54:36.281945+00:00
-- url     : https://prove2.me/theorems/0415a320-de47-52ff-a107-909ed150f0c6
-- title:
--   Finite Part Tower: is Adic Colimit of finite
-- statement:
--   The Finite Part Tower construction uses the is Adic Colimit of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L101-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L101-L113

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_27.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselian
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt GlobalTheory.AdicColimit IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out (thick thickObj thickMap jK)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FinitePartTower

theorem GlobalTheory.FinitePartTower.isAdicColimit_of_finite {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (N : Over (Sp R)) [IsFinite N.hom] : IsAdicColimit (maximalIdeal R) N := by sorry
