-- Prove2me | Theorems.hex_06.hex_aa.Thm_Formalism_MainNotions_N_K_Bk_frow_le_col
-- name    : Formalism.MainNotions.N.K.Bk.frow_le_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:58:45.329134+00:00
-- url     : https://prove2.me/theorems/06aa2fc6-daae-50f6-af09-5110894429b4
-- title:
--   Bk: frow le col
-- statement:
--   The Bk construction uses the frow le col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ToH1Cocycles.lean#L146-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ToH1Cocycles.lean#L146-L179

import Definitions.hex_5a.hex_30.Def_Formalism_AdmissibleDesigns_BkLocCol
import Definitions.hex_c6.hex_fc.Def_Formalism_AdmissibleDesigns_InvariantsMapEquivariant
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_5e.hex_39.Def_Formalism_AdmissibleDesigns_ToH1Cocycles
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.N.K.Bk.frow_le_col (n : ℕ) [ContinuousConstSMul (FractionRing (D.nd.O i)) (VT n)]
    {M : Type} [AddCommGroup M] [Module (D.nd.O i) M] (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M)
    (u : M ≃ₗ[D.nd.O i] (VT n ⧸ (Dat n).T)) (hu : ∀ g m, u (ρM g m) = (Dat n).ρA g (u m))
    {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
    (ρV : Representation (D.nd.O i) ↥(Γn i dc n) V) (qV : V →ₗ[D.nd.O i] M) (f : VT n →ₗ[D.nd.O i] V)
    (hf : ∀ g v, f ((Dat n).ρT g v) = ρV g (f v))
    (hq : ∀ x, u.symm (Submodule.Quotient.mk x) = qV (f x)) :
    (((HfW i dc VT VT' Dat n).restrictScalars (D.nd.O i)).map (Dat n).q).map (kRow (Dat n) ρM u hu) ≤
      F0col i dc n ρV ρM qV := by sorry
