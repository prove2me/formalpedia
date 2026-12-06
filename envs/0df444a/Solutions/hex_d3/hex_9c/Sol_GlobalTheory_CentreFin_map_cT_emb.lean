-- Prove2me | solution 1 for GlobalTheory.CentreFin.map_cT_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:11.412488+00:00
-- url     : https://prove2.me/submissions/2b676f1f-841e-40bd-8b9e-32a5fa8c0754

import Mathlib
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_98.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutPMulCutP
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory GlobalTheory.CentreFin
variable {n r : ℕ}
variable {J : Matrix (Fin n) (Fin n) ℂ} {X Y : Matrix (Fin n) (Fin r) ℂ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CentreFin
theorem _root_.solution (h : IsCMExt F E σ) (τ : E →+* ℂ) {a b : ℕ} (C : Matrix (Fin a) (Fin b) E) :
    (Formalism.UG.cT (σ : E →+* E) C).map τ = (C.map τ)ᴴ :=
  Matrix.ext fun i j => h.2.2.2 τ (C j i)
end GlobalTheory.CentreFin
