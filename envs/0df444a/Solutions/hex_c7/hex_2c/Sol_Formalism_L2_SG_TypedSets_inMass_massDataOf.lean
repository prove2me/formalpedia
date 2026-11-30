-- Prove2me | solution 1 for Formalism.L2.SG.TypedSets.inMass_massDataOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:55:28.818109+00:00
-- url     : https://prove2.me/submissions/ebef019e-4fcf-4827-aa7c-287df59fdbce

import Mathlib
import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TypedSets
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) (Λ : Set (Fin n → E)) {r : ℕ} (k : ℕ) (P P' : Frame E n r)
  (Kpp Kpp1 Kpp2 : Set (HA (Af F) σ J)) (MG : MeasG σ J r) (MW : MeasW σ J P) (MW' : MeasW σ J P')
  (X0 : Fin (2 * r + 2) → Fin n → E) (g1 g2 : ℕ) (du du' dπ dπ' vH vH' vN vN' : ℝ) (L : LocIn (TypP F g1 g2)) (A : AnIn)
namespace Formalism.L2.SG.TypedSets
theorem _root_.solution (h : massH σ J Λ P ≠ 0) :
    (massDataOf σ J Λ k P P' Kpp Kpp1 Kpp2 MG MW MW' X0 g1 g2 du du' dπ dπ' vH vH' vN vN' L A).InMass := by
  unfold Formalism.FourierDecayAlt.S3.MassData.InMass
  exact div_mul_cancel₀ _ h
end Formalism.L2.SG.TypedSets
