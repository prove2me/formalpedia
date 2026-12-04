-- Prove2me | Theorems.hex_02.hex_51.Thm_GlobalTheory_BjFree_latRel_torsionFree
-- name    : GlobalTheory.BjFree.latRel_torsionFree
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:27:25.654831+00:00
-- url     : https://prove2.me/theorems/0251f1b3-85f8-57e9-83a8-6c9b860b47fb
-- title:
--   Bj Free: lat Rel torsion Free
-- statement:
--   The Bj Free construction uses the lat Rel torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L104-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeBaseChangeFreeOverLocalisationCoeffRing.lean#L104-L113

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_f2.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeBaseChangeFreeOverLocalisationCoeffRing
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open GlobalTheory GlobalTheory.BjFree

theorem GlobalTheory.BjFree.latRel_torsionFree (D : D7) (hinj : Function.Injective D.what₂.OtoLL) (j : ℕ) (a : D.what₂.O) (ha : a ≠ 0)
    (x : (D.what₂.MjLat j).gen → D.what₂.O) (hx : a • x ∈ Formalism.L2.latRelSub (D.what₂.MjLat j)) :
    x ∈ Formalism.L2.latRelSub (D.what₂.MjLat j) := by sorry
