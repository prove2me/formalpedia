-- Prove2me | solution 1 for GlobalTheory.CongTop.isOpen_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:29:49.880877+00:00
-- url     : https://prove2.me/submissions/9a6960c3-b801-4898-b000-dbb88cdece60

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Theorems.hex_61.hex_d8.Thm_GlobalTheory_CongTop_isOpen_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} [CommRing S] [Algebra S A]
variable [TopologicalSpace A] [IsTopologicalRing A]
namespace GlobalTheory.CongTop
theorem _root_.solution {Λ : Submodule S (n → A)} (ho : IsOpen (Λ : Set (n → A)))
    (hc : IsCompact (Λ : Set (n → A))) : IsOpen (Formalism.UG.stabGL Λ : Set (GL n A)) :=
  Subgroup.isOpen_mono (H₁ := cong Λ 1) (fun _ h => h.1) (isOpen_cong ho hc isUnit_one)
end GlobalTheory.CongTop
