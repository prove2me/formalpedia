-- Prove2me | solution 2 for GlobalTheory.TrEll.ha_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:52.801083+00:00
-- url     : https://prove2.me/submissions/75c02002-0978-4943-bb23-6f55514f0074

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TrEll
theorem _root_.solution (g : HA k σ J) :
    Formalism.UG.cT (sigR k σ) ((HA.mat k σ J g : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) * JR k J *
      (HA.mat k σ J g : Matrix (Fin n) (Fin n) (k ⊗[F] E)) = JR k J :=
  (show ↥(HR k σ J) from g).2
end GlobalTheory.TrEll
