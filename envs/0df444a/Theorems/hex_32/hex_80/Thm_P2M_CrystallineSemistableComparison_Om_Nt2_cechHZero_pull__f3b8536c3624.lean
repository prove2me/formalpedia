-- Prove2me | Theorems.hex_32.hex_80.Thm_P2M_CrystallineSemistableComparison_Om_Nt2_cechHZero_pull__f3b8536c3624
-- name    : P2M_CrystallineSemistableComparison_Om_Nt2_cechHZero_pull__f3b8536c3624
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:17:03.418186+00:00
-- url     : https://prove2.me/theorems/328084fc-8970-5254-b8d3-b34a85cfc333
-- title:
--   P2 M Crystalline Semistable Comparison Om Nt2 cech HZero pull  f3b8536c3624: P2 M Crystalline Semistable Comparison Om Nt2 cech HZero pull  f3b8536c3624
-- statement:
--   The P2 M Crystalline Semistable Comparison Om Nt2 cech HZero pull  f3b8536c3624 construction uses the P2 M Crystalline Semistable Comparison Om Nt2 cech HZero pull  f3b8536c3624 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/ZeroOne.lean#L51-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/ZeroOne.lean#L51-L70

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_77.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
import Definitions.hex_f0.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
import Definitions.hex_b0.hex_31.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_ZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison.Om.Cech

theorem P2M_CrystallineSemistableComparison_Om_Nt2_cechHZero_pull__f3b8536c3624 : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) {κ ι : Type} (V : κ → Opens Y) (hV : iSup V = ⊤)
    (U : ι → Opens X) (hU : iSup U = ⊤) (τ : ι → κ) (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i)))
    {G : AbSheaf Y} {G' : AbSheaf X} (φ : G ⟶ (push f).obj G') (x : cechH G.obj V 0),
    (cechHZeroEquivH G' U hU : cechH G'.obj U 0 ≃+ Sheaf.H.{0} G' 0) (cechPullH f φ.hom V U τ hτ 0 x) =
      hPull f φ 0 ((cechHZeroEquivH G V hV : cechH G.obj V 0 ≃+ Sheaf.H.{0} G 0) x) := by sorry

alias «CrystallineSemistableComparison».«Om».«Nt2».«cechHZero_pull'» := P2M_CrystallineSemistableComparison_Om_Nt2_cechHZero_pull__f3b8536c3624
