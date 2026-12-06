-- Prove2me | solution 1 for GlobalTheory.RegSch.StdPos.exists_arch_frame_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:27:14.436178+00:00
-- url     : https://prove2.me/submissions/97c3374d-90c0-4131-9c5e-ce1f88e0e2ff

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_cb.hex_04.Thm_GlobalTheory_RegSch_StdPos_exists_frame_std
import Theorems.hex_dd.hex_56.Thm_GlobalTheory_RegSch_StdPos_exists_sqrt_half
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n r m : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
theorem solution [IsTotallyReal F] (hn : m + 2 * r = n) {G : Matrix (Fin m) (Fin m) E}
    {X Y : Matrix (Fin n) (Fin r) E} {I : Matrix (Fin n) (Fin m) E} {Q : Matrix (Fin m) (Fin n) E}
    (XX : cT (σ : E →+* E) X * J * X = 0) (YY : cT (σ : E →+* E) Y * J * Y = 0) (YX : cT (σ : E →+* E) Y * J * X = 1)
    (XY : cT (σ : E →+* E) X * J * Y = 1) (IX : cT (σ : E →+* E) I * J * X = 0) (IY : cT (σ : E →+* E) I * J * Y = 0)
    (XI : cT (σ : E →+* E) X * J * I = 0) (YI : cT (σ : E →+* E) Y * J * I = 0) (II : cT (σ : E →+* E) I * J * I = G)
    (QX : Q * X = 0) (QY : Q * Y = 0) (QI : Q * I = 1) (w : InfinitePlace F) (c : GL (Fin m) (w.Completion ⊗[F] E))
    (ε : Fin m → Bool) (hc : cT (sigR _ σ) c.1 * JR w.Completion G * c.1 = diagonal fun i => if ε i then 1 else -1)
    {P P' : Matrix (Fin r) (Fin n) (w.Completion ⊗[F] E)} {Q' : Matrix (Fin m) (Fin n) (w.Completion ⊗[F] E)}
    (hP : P = (cT (σ : E →+* E) Y * J).map (inclR (F := F) w.Completion))
    (hP' : P' = (cT (σ : E →+* E) X * J).map (inclR (F := F) w.Completion))
    (hQ' : Q' = Q.map (inclR (F := F) w.Completion)) :
    ∃ (b : GL (Fin n) (w.Completion ⊗[F] E)) (δ : Fin n → Bool),
      (cT (sigR _ σ) b.1 * JR w.Completion J * b.1 = diagonal fun i => if δ i then 1 else -1) ∧
      cT (sigR _ σ) (b⁻¹).1 * (b⁻¹).1 = cT (sigR _ σ) P * P +
        (cT (sigR _ σ) Q' * ((cT (sigR _ σ) (c⁻¹).1 * (c⁻¹).1) * Q' : Matrix (Fin m) (Fin n) (w.Completion ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (w.Completion ⊗[F] E)) + cT (sigR _ σ) P' * P' := by
  obtain ⟨u, hu, hσ⟩ := exists_sqrt_half σ w
  have up0 : ∀ {k : ℕ} (A : Matrix (Fin n) (Fin k) E), (cT (σ : E →+* E) A * J).map (inclR (F := F) w.Completion) =
      (cT (sigR _ σ) (A.map (inclR (F := F) w.Completion)) * JR w.Completion J :
        Matrix (Fin k) (Fin n) (w.Completion ⊗[F] E)) := fun A => by
    rw [Matrix.map_mul]; rfl
  have up : ∀ {k l : ℕ} {A : Matrix (Fin n) (Fin k) E} {B : Matrix (Fin n) (Fin l) E} {C : Matrix (Fin k) (Fin l) E},
      cT (σ : E →+* E) A * J * B = C →
      (cT (sigR _ σ) (A.map (inclR (F := F) w.Completion)) * JR w.Completion J :
        Matrix (Fin k) (Fin n) (w.Completion ⊗[F] E)) *
        B.map (inclR (F := F) w.Completion) = C.map (inclR (F := F) w.Completion) := fun h => by
    rw [← up0, ← Matrix.map_mul, h]
  have z : ∀ {k l : ℕ}, (0 : Matrix (Fin k) (Fin l) E).map (inclR (F := F) w.Completion) = 0 :=
    Matrix.map_zero _ (map_zero _)
  have o : ∀ {k : ℕ}, (1 : Matrix (Fin k) (Fin k) E).map (inclR (F := F) w.Completion) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [hP, hP', hQ', up0, up0]
  exact exists_frame_std (sigR _ σ) (JR w.Completion J) hn (Q := Q.map (inclR (F := F) w.Completion)) c ε hu hσ
    ((up XX).trans z) ((up YY).trans z) ((up YX).trans o) ((up XY).trans o) ((up IX).trans z)
    ((up IY).trans z) ((up XI).trans z) ((up YI).trans z) (up II)
    (by rw [← Matrix.map_mul, QX, z]) (by rw [← Matrix.map_mul, QY, z]) (by rw [← Matrix.map_mul, QI, o]) hc
