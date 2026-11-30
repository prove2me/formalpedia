-- Prove2me | Theorems.hex_04.hex_37.Thm_GlobalTheory_exists_addHom_tensor_int_of_biadditive
-- name    : GlobalTheory.exists_addHom_tensor_int_of_biadditive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:36:28.54734+00:00
-- url     : https://prove2.me/theorems/043791f1-a70e-5fea-85f0-26ccea4fa43b
-- title:
--   Global Theory: exists add Hom tensor int of biadditive
-- statement:
--   The Global Theory construction uses the exists add Hom tensor int of biadditive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSymmBalancedCongrOfSeparability.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSymmBalancedCongrOfSeparability.lean#L11-L19

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeIntCut
open ReciprocityTheory.ChartRestriction.G.TB (dAct bilinPart)
open GlobalTheory

theorem GlobalTheory.exists_addHom_tensor_int_of_biadditive {M N P : Type} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : M → N → P) (h1 : ∀ m m' n, f (m + m') n = f m n + f m' n)
    (h2 : ∀ m n n', f m (n + n') = f m n + f m n') :
    ∃ g : M ⊗[ℤ] N →+ P, ∀ m n, g (m ⊗ₜ[ℤ] n) = f m n := by sorry
