-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.pts_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:36.531641+00:00
-- url     : https://prove2.me/submissions/c8831ec4-c831-49c3-9d79-003f4c2fe5dd

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution {k : ℕ} {U : Scheme.{0}} {z z' : Sx (cech f) k U} (e : pts f z = pts f z') : z = z' := by
  obtain ⟨x, h, hz⟩ := pts_spec f z
  obtain ⟨x', h', hz'⟩ := pts_spec f z'
  have hx : x = x' := (h 0).symm.trans ((congrArg (· ≫ f) (congrFun e 0)).trans (h' 0))
  subst hx
  have key : ∀ (a b : Fin (k + 1) → (U ⟶ Y)) (ha : ∀ i, a i ≫ f = x) (hb : ∀ i, b i ≫ f = x),
      a = b → cechPt f k x a ha = cechPt f k x b hb := by
    rintro a b ha hb rfl
    rfl
  exact hz.trans ((key _ _ _ _ e).trans hz'.symm)
end UpperTheory.Gal.KunnethLefschetz.G
