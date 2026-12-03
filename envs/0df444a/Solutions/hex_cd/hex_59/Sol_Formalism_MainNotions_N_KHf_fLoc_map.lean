-- Prove2me | solution 1 for Formalism.MainNotions.N.KHf.fLoc_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:38.737945+00:00
-- url     : https://prove2.me/submissions/e3f28960-3150-4b86-9e05-ec19f8cd1098

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Theorems.hex_70.hex_4d.Thm_Formalism_MainNotions_N_KHf_finLoc_map
import Theorems.hex_8d.hex_cf.Thm_Formalism_MainNotions_N_KHf_fZ_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) {n : ℕ}
  {V : Type} [AddCommGroup V] [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing (D.nd.O i)) W] [Module (D.nd.O i) W]
    [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) W]
  {M : Type} [AddCommGroup M] [Module (D.nd.O i) M]
namespace Formalism.MainNotions.N.KHf
theorem _root_.solution (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M) (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V)
    (f : M →ₗ[D.nd.O i] V) (hf : ∀ g m, f (ρM g m) = ρ g (f m)) (c : ↥(Γn i dc n) → M)
    (hc : c ∈ fPre i dc n (locRep ρM) mkK) : (fun g => f (c g)) ∈ fZ i dc n ρ := by
  by_cases hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)
  · unfold fPre at hc
    rw [fZ_pos i dc (locRep ρM) hn] at hc
    rw [fZ_pos i dc ρ hn]
    exact finLoc_map _ _ _ ρ ρM f hf c hc
  · unfold fZ
    rw [dif_neg hn]
    trivial
end Formalism.MainNotions.N.KHf
