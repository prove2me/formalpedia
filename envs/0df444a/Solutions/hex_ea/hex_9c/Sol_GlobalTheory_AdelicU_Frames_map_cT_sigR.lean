-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.map_cT_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:34:20.150126+00:00
-- url     : https://prove2.me/submissions/9cac7dea-4082-4211-9ac5-29cd4c6ee226

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w)
    (y : Matrix (Fin n) (Fin n) (w.Completion ⊗[F] E)) :
    (cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR _ σ) y).map (infEmb τ) = (y.map (infEmb τ))ᴴ := by
  ext i j
  exact (infEmb_sigR h τ _).symm
end GlobalTheory.AdelicU.Frames
