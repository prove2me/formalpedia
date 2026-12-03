-- Prove2me | Theorems.hex_08.hex_ff.Thm_GlobalTheory_ToricRational_toBar_algebraMap
-- name    : GlobalTheory.ToricRational.toBar_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:38.106026+00:00
-- url     : https://prove2.me/theorems/08ff1133-be87-536b-83da-3ca2b88f9a97
-- title:
--   Toric Rational: to Bar algebra Map
-- statement:
--   The Toric Rational construction uses the to Bar algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsValueTiedOfIsToricElt.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsValueTiedOfIsToricElt.lean#L64-L67

import Mathlib
import Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X}

theorem GlobalTheory.ToricRational.toBar_algebraMap (i : X.Tw) (a : X.O0 i) :
    toBar X i (algebraMap (X.O0 i) _ a) = algebraMap (X.O i) (Kbar X i) (algebraMap (X.O0 i) (X.O i) a) := by sorry
