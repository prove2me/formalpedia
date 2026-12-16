-- Prove2me | Theorems.hex_42.hex_1d.Thm_GlobalTheory_GalCover_exists_isCN_galois_of_finite
-- name    : GlobalTheory.GalCover.exists_isCN_galois_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:09:02.067252+00:00
-- url     : https://prove2.me/theorems/421d478b-472c-5661-88cf-3a88d583a6e2
-- title:
--   Gal Cover: exists is CN galois of finite
-- statement:
--   The Gal Cover construction uses the exists is CN galois of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteNormalGaloisCoverOfFinite.lean#L18-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteNormalGaloisCoverOfFinite.lean#L18-L115

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_73.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalGaloisCoverOfFinite
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GalCover

theorem GlobalTheory.GalCover.exists_isCN_galois_of_finite : ∀ (A R : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing R] [IsDomain R] (b : A →+* R), IsCN A → b.Finite → Function.Injective b → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsLocalRing R') (θ : R →+* R'), IsCN R' ∧ IsLocalHom θ ∧ Function.Injective θ ∧ θ.Finite ∧ ∀ r : R, (∀ σ : R' ≃+* R', IsOfFinOrder σ → (∀ a, σ (θ (b a)) = θ (b a)) → σ (θ r) = θ r) → r ∈ b.range := by sorry
