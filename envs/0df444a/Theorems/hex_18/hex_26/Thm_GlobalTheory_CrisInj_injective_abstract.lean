-- Prove2me | Theorems.hex_18.hex_26.Thm_GlobalTheory_CrisInj_injective_abstract
-- name    : GlobalTheory.CrisInj.injective_abstract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:56.543457+00:00
-- url     : https://prove2.me/theorems/18264065-4991-5788-a35f-72e94e004ee5
-- title:
--   Cris Inj: injective abstract
-- statement:
--   The Cris Inj construction uses the injective abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodTensorMapInjective.lean#L59-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodTensorMapInjective.lean#L59-L74

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisInj

theorem GlobalTheory.CrisInj.injective_abstract {A O C S F L B ι : Type*} [CommRing A] [CommRing O] [CommRing C] [CommRing S] [Field F]
    [Field L] [Algebra F L] [CommRing B] [Algebra F B] [Fintype ι] (p : A →+* C) (q : O →+* C) (t : C →+* S)
    (o : O →+* L) (κ : L →+* S) (hκ : ∀ c, κ (o c) = t (q c)) (v : ι → O)
    (hv : LinearIndependent F fun i => o (v i)) (hC : ∀ z : C, ∃ a : ι → A, z = ∑ i, p (a i) * q (v i))
    (u : S) (hu : IsUnit u) (hS : ∀ y : S, ∃ (D : ℕ) (z : C), u ^ D * y = t z) (j : A →+* B)
    (hj : Function.Injective j) (Λ : S →+* L ⊗[F] B) (h1 : ∀ c, Λ (κ c) = c ⊗ₜ[F] (1 : B))
    (h2 : ∀ a, Λ (t (p a)) = (1 : L) ⊗ₜ[F] j a) : Function.Injective Λ := by sorry
