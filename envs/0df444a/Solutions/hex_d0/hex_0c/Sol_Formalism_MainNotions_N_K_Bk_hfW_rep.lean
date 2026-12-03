-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Bk.hfW_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T19:01:07.977374+00:00
-- url     : https://prove2.me/submissions/6bc8eeed-8323-47bf-afb1-48163cf2c32b

import Definitions.hex_5a.hex_30.Def_Formalism_AdmissibleDesigns_BkLocCol
import Definitions.hex_c6.hex_fc.Def_Formalism_AdmissibleDesigns_InvariantsMapEquivariant
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_5e.hex_39.Def_Formalism_AdmissibleDesigns_ToH1Cocycles
import Theorems.hex_21.hex_5f.Thm_Formalism_MainNotions_N_KBKa_mk_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Bk
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N
  Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf Formalism.RepresentationBoundsCohomology.SF Formalism.MainNotions.N.K.Sel
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  [TopologicalSpace (FractionRing (D.nd.O i))] [IsTopologicalAddGroup (FractionRing (D.nd.O i))]
  [ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i))]
  (VT VT' : ℕ → Type)
  [∀ w, AddCommGroup (VT w)] [∀ w, Module (D.nd.O i) (VT w)] [∀ w, TopologicalSpace (VT w)]
  [∀ w, IsTopologicalAddGroup (VT w)] [∀ w, ContinuousSMul (D.nd.O i) (VT w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT w)]
  [∀ w, AddCommGroup (VT' w)] [∀ w, Module (D.nd.O i) (VT' w)] [∀ w, TopologicalSpace (VT' w)]
  [∀ w, IsTopologicalAddGroup (VT' w)] [∀ w, ContinuousSMul (D.nd.O i) (VT' w)]
  [∀ w, Module (FractionRing (D.nd.O i)) (VT' w)] [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (VT' w)]
  (Dat : ∀ w, Formalism.RepresentationBoundsCohomology.LOC.LatData (D.nd.O i) ↥(Γn i dc w) (VT w) (VT' w))
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT)]
  [∀ w, Module (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
  [∀ w, IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat w).ρT')]
namespace Formalism.MainNotions.N.K.Bk
theorem _root_.solution (n : ℕ) [ContinuousConstSMul (FractionRing (D.nd.O i)) (VT n)] (h : ReciprocityTheory.Gal.H1 (Dat n).ρT)
    (hh : h ∈ HfW i dc VT VT' Dat n) :
    ∃ c : ReciprocityTheory.Gal.Z1 (Dat n).ρT,
      Submodule.mkQ ((ReciprocityTheory.Gal.B1 (Dat n).ρT).comap (ReciprocityTheory.Gal.Z1 (Dat n).ρT).subtype) c = h ∧
      c.1 ∈ fZ i dc n (Dat n).ρT := by
  let S : Submodule (FractionRing (D.nd.O i)) (ReciprocityTheory.Gal.H1 (Dat n).ρT) :=
    { carrier := {a | ∃ c : ReciprocityTheory.Gal.Z1 (Dat n).ρT,
        Submodule.mkQ ((ReciprocityTheory.Gal.B1 (Dat n).ρT).comap (ReciprocityTheory.Gal.Z1 (Dat n).ρT).subtype) c = a ∧
        c.1 ∈ fZ i dc n (Dat n).ρT}
      zero_mem' := ⟨0, map_zero _, (fZ i dc n (Dat n).ρT).zero_mem⟩
      add_mem' := by
        rintro a b ⟨c, rfl, hc⟩ ⟨c', rfl, hc'⟩
        exact ⟨c + c', map_add _ _ _, (fZ i dc n (Dat n).ρT).add_mem hc hc'⟩
      smul_mem' := by
        rintro k a ⟨c, rfl, hc⟩
        obtain ⟨kc, hkc, hmk⟩ := KBKa.mk_smul (Dat n).ρT k c
        refine ⟨kc, hmk, ?_⟩
        rw [hkc]
        exact (fZ i dc n (Dat n).ρT).smul_mem k hc }
  have hle : HfW i dc VT VT' Dat n ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, rfl, hc⟩
  exact hle hh
end Formalism.MainNotions.N.K.Bk
