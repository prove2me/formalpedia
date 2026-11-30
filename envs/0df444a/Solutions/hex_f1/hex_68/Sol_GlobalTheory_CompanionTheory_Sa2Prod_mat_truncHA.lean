-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.mat_truncHA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:57:46.716417+00:00
-- url     : https://prove2.me/submissions/09003594-fb6d-4372-9556-52f0d964e2ae

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {d : AF F}
    (hd : algebraMap (AF F) (AF F ⊗[F] E) d * algebraMap (AF F) (AF F ⊗[F] E) d =
      algebraMap (AF F) (AF F ⊗[F] E) d) (g : HA (AF F) σ J) :
    ((HA.mat (AF F) σ J (truncHA σ J hd g)).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) =
      trunc (algebraMap (AF F) (AF F ⊗[F] E) d) (HA.mat (AF F) σ J g).1 := rfl
end GlobalTheory.CompanionTheory.Sa2Prod
