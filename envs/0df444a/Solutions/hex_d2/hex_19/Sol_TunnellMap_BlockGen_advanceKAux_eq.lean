-- Prove2me | solution 1 for TunnellMap.BlockGen.advanceKAux_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:58:22.378614+00:00
-- url     : https://prove2.me/submissions/3bb263e6-fc94-4f9f-8bdc-17d8483e79fa

import Definitions.hex_74.hex_69.Def_TunnellMap_KernelArith
import Definitions.hex_26.hex_ba.Def_TunnellMap_BlockGeneratorCorrect
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Theorems.hex_91.hex_ab.Thm_TunnellMap_BlockGen_blockRecordsK_eq

set_option autoImplicit true
open TunnellMap
open OrderedGenerator
open TunnellMap.BlockGen
variable {n : ℤ} {p : Triple}
variable {s : BResidual n}
namespace TunnellMap.BlockGen
theorem _root_.solution (hn : 0 ≤ n)
    (F : OrthogonalFrame (tau (residualSourceLift s))) :
    ∀ (fuel : ℕ) (st : GenState), 1 ≤ st.nextBlock →
      (hMax n + 1 - st.nextBlock).toNat ≤ fuel →
      advanceKAux s F fuel st = advance s F st := by
  intro fuel
  induction fuel with
  | zero =>
      rintro ⟨h, pend⟩ h1 hfuel
      cases pend with
      | cons r rest => rw [advanceKAux, advance]
      | nil =>
          have h1' : (1 : ℤ) ≤ h := h1
          have hfuel' : (hMax n + 1 - h).toNat ≤ 0 := hfuel
          have hgt : ¬ h ≤ hMax n := by omega
          rw [advanceKAux, advance, if_neg hgt]
  | succ fuel ih =>
      rintro ⟨h, pend⟩ h1 hfuel
      cases pend with
      | cons r rest => rw [advanceKAux, advance]
      | nil =>
          have h1' : (1 : ℤ) ≤ h := h1
          have hfuel' : (hMax n + 1 - h).toNat ≤ fuel + 1 := hfuel
          by_cases hle : h ≤ hMax n
          · rw [advanceKAux, advance, if_pos hle, if_pos hle,
              blockRecordsK_eq hn F h1' hle,
              ih ⟨h + 1, blockRecords s F h⟩
                (show (1 : ℤ) ≤ h + 1 by omega)
                (show (hMax n + 1 - (h + 1)).toNat ≤ fuel by omega)]
          · rw [advanceKAux, advance, if_neg hle, if_neg hle]
end TunnellMap.BlockGen
