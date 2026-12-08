-- Prove2me | solution 3 for GlobalTheory.DefU.isSat_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:59:40.455478+00:00
-- url     : https://prove2.me/submissions/f0e8ec28-921f-49fe-981e-134b6b14a949

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Formalism.MainNotions.N GlobalTheory.DefiniteBC
attribute [local instance] host_isCMField
variable {R : Ranks} (H : Host R)
variable {H} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
theorem solution {n : ℕ} (π : AutSub H.E n) (w : PlE H) (α : Fin (n / 2) → ℂˣ) : π.IsSat w α ↔ IsSatAt π.V w α := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsSat; try unfold IsSatAt; first | tauto | simp_all | grind | aesop)
