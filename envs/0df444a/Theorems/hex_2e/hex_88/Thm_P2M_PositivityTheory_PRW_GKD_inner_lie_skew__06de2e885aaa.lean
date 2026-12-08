-- Prove2me | Theorems.hex_2e.hex_88.Thm_P2M_PositivityTheory_PRW_GKD_inner_lie_skew__06de2e885aaa
-- name    : P2M_PositivityTheory_PRW_GKD_inner_lie_skew__06de2e885aaa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:18.239847+00:00
-- url     : https://prove2.me/theorems/2e889197-982a-56c7-aeb2-3ea8928d0f7a
-- title:
--   P2 M Positivity Theory PRW GKD inner lie skew  06de2e885aaa: P2 M Positivity Theory PRW GKD inner lie skew  06de2e885aaa
-- statement:
--   The P2 M Positivity Theory PRW GKD inner lie skew  06de2e885aaa construction uses the P2 M Positivity Theory PRW GKD inner lie skew  06de2e885aaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/LieSkew.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/GelfandKazhdanDuality/LieSkew.lean#L72-L94

import Mathlib
import Definitions.hex_7a.hex_ab.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_PairingL2
import Definitions.hex_c5.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasDerivAtLpOfDominated
import Definitions.hex_cc.hex_0d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_LieSkew
import Theorems.hex_b4.hex_ba.Thm_PositivityTheory_PRW_GKD_memL2_normalised_cusp_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.GKD
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_PositivityTheory_PRW_GKD_inner_lie_skew__06de2e885aaa (hB : GlobalTheory.Published.CuspFormsBoundedGL) (μ : Measure (GA E a)) [μ.IsHaarMeasure]
    {π : CuspSub E a} (hπ : IsNormalised π) (X : Lie E a) (f g : π.V) :
    ⟪toL2ₗ μ π.V (memL2_normalised_cusp_form hB μ hπ) (π.op (.lie X) f), toL2ₗ μ π.V (memL2_normalised_cusp_form hB μ hπ) g⟫_ℂ +
      ⟪toL2ₗ μ π.V (memL2_normalised_cusp_form hB μ hπ) f,
        toL2ₗ μ π.V (memL2_normalised_cusp_form hB μ hπ) (π.op (.lie X) g)⟫_ℂ = 0 := by sorry

alias «PositivityTheory».«PRW».«GKD».«inner_lie_skew'» := P2M_PositivityTheory_PRW_GKD_inner_lie_skew__06de2e885aaa
