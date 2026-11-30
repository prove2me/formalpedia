-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameAB.resS_eq_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:37:26.41019+00:00
-- url     : https://prove2.me/submissions/cc20306a-90d2-4312-8ba6-0fabbe3cd99e

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Theorems.hex_99.hex_22.Thm_GlobalTheory_GeoActCompare_TameAB_swapAE_idealHat
import Theorems.hex_09.hex_df.Thm_GlobalTheory_GeoActCompare_resI_eq_mk_iff
import Theorems.hex_76.hex_2e.Thm_GlobalTheory_GeoActCompare_resS_eq_resI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameAB
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} (w : Formalism.L2.DIV.Pl D.host.E) (hw : I ≤ w.asIdeal)
    (s : LatticeBasisLifts.OAf D) (z : Af D.host.F ⊗[D.host.F] D.host.E) (hs : (s : EAf D) = swapAE D z) (a : 𝓞 D.host.E)
    (hz : z - (1 : Af D.host.F) ⊗ₜ (a : D.host.E) ∈ LevelLiftConditions.idealHat D I) :
    Formalism.L2.DIV.resS D.host.F w s = Ideal.Quotient.mk w.asIdeal a := by
  obtain ⟨t, ht, e⟩ := swapAE_idealHat hz
  rw [resS_eq_resI, resI_eq_mk_iff]
  have : s - Formalism.L2.DIV.oToS D.host.F D.host.E a = t := by
    apply Subtype.ext
    rw [e, RingHom.map_sub, ← hs]
    rfl
  rw [this]
  exact Ideal.map_mono hw ht
end GlobalTheory.GeoActCompare.TameAB
