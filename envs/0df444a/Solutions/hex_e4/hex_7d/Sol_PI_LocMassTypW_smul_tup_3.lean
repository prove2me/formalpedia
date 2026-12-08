-- Prove2me | solution 3 for PI.LocMassTypW.smul_tup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:38.724422+00:00
-- url     : https://prove2.me/submissions/fa6ae202-a129-4601-8a4a-3a9969565e7d

import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
theorem solution (k : HA (Fv F v) σ J) {a : ℕ} (X : Fin a → Fin n → Fv F v ⊗[F] E) (b : Fin a) :
    (k • X) b = lin (Fv F v) σ J k (X b) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lin; first | rfl | omega | ring | norm_num | simp_all | grind)
