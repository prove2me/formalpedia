-- Prove2me | Theorems.hex_30.hex_8d.Thm_GlobalTheory_TrFinite_charpoly_conj_ratEmb
-- name    : GlobalTheory.TrFinite.charpoly_conj_ratEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:46:12.408378+00:00
-- url     : https://prove2.me/theorems/308de543-ed58-5aad-8b6e-efa40d5d01da
-- title:
--   Tr Finite: charpoly conj rat Emb
-- statement:
--   The Tr Finite construction uses the charpoly conj rat Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePreimageOfNhdsZero.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePreimageOfNhdsZero.lean#L57-L62

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.TrFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TrFinite.charpoly_conj_ratEmb (γ : GRat σ J) (x : GAd σ J) :
    (((matHom (AF F) σ J (x⁻¹ * ratEmb σ J γ * x) : GL (Fin n) (AF F ⊗[F] E)) :
      Matrix (Fin n) (Fin n) (AF F ⊗[F] E))).charpoly = γ.1.1.charpoly.map (inclR (AF F)) := by sorry
