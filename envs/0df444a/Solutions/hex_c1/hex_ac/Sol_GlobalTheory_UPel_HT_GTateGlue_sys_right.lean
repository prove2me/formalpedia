-- Prove2me | solution 1 for GlobalTheory.UPel.HT.GTateGlue.sys_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:21.432411+00:00
-- url     : https://prove2.me/submissions/b4555805-51a6-4dc2-81e0-a25718b4d388

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCommutatorPairingConstHolomorphicFamilyAn
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitive
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSectionOfAnalytic
import Theorems.hex_a3.hex_dd.Thm_GlobalTheory_UPel_HT_GTateGlue_crt_pow_right
import Theorems.hex_7a.hex_18.Thm_GlobalTheory_UPel_HT_GTateGlue_cp_pos
import Theorems.hex_b6.hex_8c.Thm_GlobalTheory_UPel_HT_GTateGlue_cp_coprime
import Theorems.hex_4e.hex_64.Thm_GlobalTheory_UPel_HT_GTateGlue_cp_coprime_pow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.GTateGlue
variable {G : Type} [CommGroup G]
variable (p : ℕ) [hp : Fact p.Prime]
variable {p} {f g : ℕ → G} (hf : ∀ n, 0 < n → n.Coprime p → f n ^ n = 1) (hg : ∀ e, g e ^ p ^ e = 1)
include hf hg
namespace GlobalTheory.UPel.HT.GTateGlue
theorem _root_.solution {n : ℕ} (hn : 0 < n) : sys p f g n ^ p ^ n.factorization p = f (cp p n) :=
  crt_pow_right (cp_coprime_pow p hn) (hf _ (cp_pos p hn) (cp_coprime p hn)) (hg _)
end GlobalTheory.UPel.HT.GTateGlue
