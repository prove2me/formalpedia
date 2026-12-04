-- Prove2me | solution 1 for GlobalTheory.Orb.exists_isTestFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:43.262155+00:00
-- url     : https://prove2.me/submissions/c042131a-610e-4b56-abdb-17870cf4015b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [instance] TypeData.acg TypeData.mod TypeData.fd
variable {Hs : InfinitePlace F → Type} [∀ w, NormedAddCommGroup (Hs w)] [∀ w, InnerProductSpace ℂ (Hs w)]
  [∀ w, CompleteSpace (Hs w)]
variable {Ψ : ∀ w : InfinitePlace F, EmbOver E w} {D : ∀ w, GArch σ J w →* (Hs w →L[ℂ] Hs w)} {T : TypeData σ J L} {U : UnitaryAuxiliaryPlaceData σ J L}
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)}
open Classical
omit [Submodule.IsLattice E L]
namespace GlobalTheory.Orb
theorem _root_.solution (hu : U.u ∉ T.S) (μf : ∀ v, Measure (GLoc σ J v)) (h : ∀ v : T.S, GLoc σ J v → ℂ)
    (hh : ∀ v : T.S, h v ∈ CcLoc σ J v) {t : Fin n → (Fv F U.u)ˣ} (ht : t ∈ strictTorus n U.ϖ)
    {rest : ∀ v, GLoc σ J v → ℂ} (hr : IsFinFamily σ J L rest) :
    ∃ ff, IsTestFin T U μf ff ∧ (∀ v : T.S, ff v = conv (μf v) (conv (μf v) (T.idem μf v) (h v)) (T.idem μf v)) ∧
      ff U.u = U.frame.cosetFn t ∧ ∀ v ∉ T.S, v ≠ U.u → ff v = rest v := by
  let ff : ∀ v, GLoc σ J v → ℂ := fun v =>
    if hv : v ∈ T.S then conv (μf v) (conv (μf v) (T.idem μf ⟨v, hv⟩) (h ⟨v, hv⟩)) (T.idem μf ⟨v, hv⟩)
    else Function.update rest U.u (U.frame.cosetFn t) v
  have h1 : ∀ v : T.S, ff v = conv (μf v) (conv (μf v) (T.idem μf v) (h v)) (T.idem μf v) := fun v => dif_pos v.2
  have h2 : ff U.u = U.frame.cosetFn t := (dif_neg hu).trans (Function.update_self ..)
  have h3 : ∀ v ∉ T.S, v ≠ U.u → ff v = rest v := fun v hv hv' => (dif_neg hv).trans (Function.update_of_ne hv' ..)
  refine ⟨ff, ⟨hu, fun v => ⟨_, hh v, h1 v⟩, ⟨t, ht, h2⟩, fun v hv hv' => h3 v hv hv' ▸ hr.1 v, ?_⟩, h1, h2, h3⟩
  filter_upwards [hr.2, T.S.eventually_cofinite_notMem, eventually_cofinite_ne U.u] with v e hv hv'
  rw [h3 v hv hv', e]
end GlobalTheory.Orb
