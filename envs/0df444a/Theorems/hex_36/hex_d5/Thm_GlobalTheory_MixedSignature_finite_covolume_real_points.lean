-- Prove2me | Theorems.hex_36.hex_d5.Thm_GlobalTheory_MixedSignature_finite_covolume_real_points
-- name    : GlobalTheory.MixedSignature.finite_covolume_real_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:15.518555+00:00
-- url     : https://prove2.me/theorems/36d5997e-6e45-55b4-960c-d175c95672da
-- title:
--   Mixed Signature: finite covolume real points
-- statement:
--   The Mixed Signature construction uses the finite covolume real points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteCovolumeLatticeStabiliserUnitaryRealPoints.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteCovolumeLatticeStabiliserUnitaryRealPoints.lean#L90-L91

import Mathlib
import Definitions.hex_5e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundOrthonormalFrame
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDataLattice
import Definitions.hex_05.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeGramEqSgn
import Definitions.hex_86.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralConj
import Definitions.hex_bf.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCovolumeRealPoints
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_e7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCovolumeLatticeStabiliserUnitaryRealPoints
import Theorems.hex_8d.hex_32.Thm_GlobalTheory_Mem_CovolTransport_finite_covolume_real_points

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MixedSignature
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct

theorem GlobalTheory.MixedSignature.finite_covolume_real_points : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (L : Submodule (𝓞 E) (Fin M → E)), L.FG → Submodule.span E (L : Set (Fin M → E)) = ⊤ → ∀ ν : Measure (HA (Ainf F) σ J), ν.IsHaarMeasure → ∃ Ω : Set (HA (Ainf F) σ J), MeasurableSet Ω ∧ ν Ω < ⊤ ∧ ∀ g : HA (Ainf F) σ J, ∃ γ ∈ Formalism.UG.UJ (σ : E →+* E) J, (∀ x, x ∈ L ↔ (γ : Matrix (Fin M) (Fin M) E).mulVec x ∈ L) ∧ ∃ w ∈ Ω, HA.mat (Ainf F) σ J g = Formalism.UG.bc (inclR (F := F) (Ainf F)) γ * HA.mat (Ainf F) σ J w := by sorry
