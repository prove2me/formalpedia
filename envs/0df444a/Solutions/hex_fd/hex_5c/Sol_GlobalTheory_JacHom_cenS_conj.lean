-- Prove2me | solution 1 for GlobalTheory.JacHom.cenS_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:06:21.763023+00:00
-- url     : https://prove2.me/submissions/523f698a-4f44-4019-8c48-bf88ad8c1ebe

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
import Theorems.hex_ba.hex_65.Thm_GlobalTheory_JacHom_symplOH_mul_mt_right
import Theorems.hex_d9.hex_08.Thm_GlobalTheory_JacHom_witt_extension_hom_mul_embedded_anisotropic
import Theorems.hex_12.hex_29.Thm_GlobalTheory_JacHom_extX_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JacHom
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {T : HSp D} (x : Mx D T.rank ρ)
namespace GlobalTheory.JacHom
theorem _root_.solution (n : GA D S) (g : GA D S₀) :
    cenS d T x (d.emb0 g * n * (d.emb0 g)⁻¹) = cenS d T x n := by
  rw [cenS, cenS, extX_conj, symplOH_mul_mt_right, ← map_inv, inv_inv, witt_extension_hom_mul_embedded_anisotropic]
end GlobalTheory.JacHom
