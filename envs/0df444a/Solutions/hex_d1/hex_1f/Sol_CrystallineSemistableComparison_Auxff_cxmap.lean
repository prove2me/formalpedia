-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.cxmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:43.282546+00:00
-- url     : https://prove2.me/submissions/2adf2577-68b6-4a85-a23d-753513d02ca8

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_f2.hex_49.Thm_CrystallineSemistableComparison_P_cxcup_cls
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R}
    {K' : Cx.{t} R'} {L' : Cx.{t'} R'} {M' : Cx.{u} R'} (P : CxPairing K L M) (Q : CxPairing K' L' M')
    (a : Cx.Hom K K' σ) (b : Cx.Hom L L' σ) (c : Cx.Hom M M' σ)
    (hc : ∀ {p q n : ℕ} (h : p + q = n) x y, c.f n (P.μ h x y) = Q.μ h (a.f p x) (b.f q y))
    {p q n : ℕ} (h : p + q = n) (x : K.H p) (y : L.H q) :
    c.mapH n (P.cup h x y) = Q.cup h (a.mapH p x) (b.mapH q y) := by
  obtain ⟨a0, ha0, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K p).1 x
  obtain ⟨b0, hb0, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L q).1 y
  have ha1 : K'.d p (a.f p a0) = 0 := by rw [a.comm, ha0, map_zero]
  have hb1 : L'.d q (b.f q b0) = 0 := by rw [b.comm, hb0, map_zero]
  have hc1 : M'.d n (c.f n (P.μ h a0 b0)) = 0 := by rw [c.comm, closed P h a0 b0 ha0 hb0, map_zero]
  rw [CrystallineSemistableComparison.P.cxcup_cls P h a0 b0 ha0 hb0 (closed P h a0 b0 ha0 hb0), CrystallineSemistableComparison.P.mapH_cls a p a0 ha0 ha1,
    CrystallineSemistableComparison.P.mapH_cls b q b0 hb0 hb1, CrystallineSemistableComparison.P.cxcup_cls Q h _ _ ha1 hb1 (closed Q h _ _ ha1 hb1),
    CrystallineSemistableComparison.P.mapH_cls c n _ _ hc1]
  exact cls_congr _ (hc h a0 b0) _ _
end CrystallineSemistableComparison.Auxff
