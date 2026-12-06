-- Prove2me | solution 2 for GlobalTheory.ThetaConst.smul_modN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:58.297081+00:00
-- url     : https://prove2.me/submissions/a7f2f18d-194f-4090-9529-2d5ad8db7e2f

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_da.hex_c1.Thm_GlobalTheory_FullLevel_mem_iff_modN
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.ThetaConst
theorem _root_.solution {t : 𝓞 E} (ht : t ∈ l.Mb) {a : Dw.La} (ha : a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La)) :
    Dw.ModN l.M (t • a) := by
  rw [← FullLevel.mem_iff_modN, ← l.prod, Submodule.mul_smul]
  exact Submodule.smul_mem_smul ht ha
end GlobalTheory.ThetaConst
