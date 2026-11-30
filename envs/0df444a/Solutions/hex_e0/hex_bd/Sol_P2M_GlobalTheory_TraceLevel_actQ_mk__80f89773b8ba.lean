-- Prove2me | solution 1 for P2M_GlobalTheory_TraceLevel_actQ_mk__80f89773b8ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:12:18.892285+00:00
-- url     : https://prove2.me/submissions/96bbcdbf-a165-49e9-8f96-e281cc7cb494

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePairingInjectiveEquivariantLevelMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.TraceLevel
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
  {A A' : GRep ↥(GK K) ℚ_[l] LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
  {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} {lam : LL →ₗ[ℚ_[l]] ℚ_[l]}
  (h2 : ∀ y, y ∈ LA'.T ↔ ∀ x ∈ LA.T, ∃ a : O, m x y = algebraMap O LL a)
  (hlam : ∀ a : LL, (∀ b : O, ∃ u : ℤ_[l], lam (a * algebraMap O LL b) = (u : ℚ_[l])) ↔
      ∃ b : O, algebraMap O LL b = a)
variable {r : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod (l ^ r)) M]
  (e : (↥LA.T ⧸ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T)) ≃+ M)
omit [TopologicalSpace LL]
namespace GlobalTheory.TraceLevel
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    (L : Lattice (O := O) ρ) (I : Submodule O ↥L.T) (hI : StableSub L I) (h : G) (x : ↥L.T) :
    actQ L I hI h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (actT L h x) := rfl
end GlobalTheory.TraceLevel
