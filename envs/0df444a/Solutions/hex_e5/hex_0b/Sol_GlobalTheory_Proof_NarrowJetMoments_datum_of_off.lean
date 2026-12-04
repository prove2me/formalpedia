-- Prove2me | solution 1 for GlobalTheory.Proof.NarrowJetMoments.datum_of_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:49.709701+00:00
-- url     : https://prove2.me/submissions/32951781-83b6-4270-9a7e-abcd68268d22

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_6a.hex_d7.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ConjReal
import Definitions.hex_24.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JetSumTable
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardKernelAtTorus
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Theorems.hex_8f.hex_7d.Thm_GlobalTheory_Proof_NarrowJetMoments_homAt_anti
import Theorems.hex_89.hex_5e.Thm_GlobalTheory_Proof_NarrowJetMoments_mulLat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NarrowJetMoments
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
variable {X : Fields} {a b : ℕ} {SB Sall : Finset (HeightOneSpectrum (𝓞 X.E))} {T cA cB' : ℕ}
  {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)} {w : HeightOneSpectrum (𝓞 X.K)}
namespace GlobalTheory.Proof.NarrowJetMoments
theorem _root_.solution (hS : SB ⊆ Sall) (hT0 : T ≠ 0) (hT : ∀ P ∈ SB, (T : 𝓞 X.E) ∉ P.asIdeal) {Ξ : HomE X.E a b → X.K}
    (h : JetSumTable.OffDatum cA (T * cB') N N' SB w Ξ) : StandardKernelAtTorus.DatumOffT SB Sall cA cB' N N' w Ξ := by
  have hm : divLat cA (homAt Sall N N') ≤ divLat cA (homAt SB N N') := Submodule.comap_mono (homAt_anti hS)
  refine ⟨fun x _ x' hx' hd => ?_, fun x hx => (h x (hm hx)).1⟩
  have := (h x' (hm hx')).2 (x - x') (by rwa [mulLat_mul hT0 hT])
  rwa [add_sub_cancel] at this
end GlobalTheory.Proof.NarrowJetMoments
