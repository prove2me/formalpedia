-- Prove2me | Theorems.hex_0f.hex_ef.Thm_GlobalTheory_UseLoc_Cases_AdmW_extRep_mk
-- name    : GlobalTheory.UseLoc.Cases.AdmW.extRep_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:56.906271+00:00
-- url     : https://prove2.me/theorems/0fef83d4-37d7-5cad-8c3b-000b0acc5c98
-- title:
--   Adm W: ext Rep mk
-- statement:
--   The Adm W construction uses the ext Rep mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActExtLApply.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActExtLApply.lean#L122-L125

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientKerIffFullLattices
import Definitions.hex_9a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActExtLApply
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.Cases GlobalTheory.UseLoc.Cases.AdmW
open GlobalTheory.AdmLoc
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O] [Algebra O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (X : Type) [AddCommGroup X] [Module O X] (χ₁ : G →* Oˣ) (z : G → ↥L.T ⊗[O] X)
variable {L X χ₁ z}
variable (L X χ₁ z)

theorem GlobalTheory.UseLoc.Cases.AdmW.extRep_mk (hz : tableLineDegreeTwo.IsCoc L X χ₁ z) (lam : O) (a : ℕ) (hX : ∀ x : X, lam ^ a • x = 0) (g : G)
    (p : (↥L.T ⊗[O] X) × O) :
    extRep L X χ₁ z hz lam a hX g (Submodule.Quotient.mk p) = Submodule.Quotient.mk (tableLineDegreeTwo.actExt L X χ₁ z g p) := by sorry
