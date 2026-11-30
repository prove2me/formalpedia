-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.det_machine_of_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:45:37.126868+00:00
-- url     : https://prove2.me/submissions/8eae9c4b-68a0-418e-beba-4ed3e984652e

import Theorems.hex_99.hex_38.Thm_HypergraphUnreliability_FPRAS_coin_bridge
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

open Turing.MultiTapeTM STOC2027BoolCSP.Approximation

namespace STOC2027BoolCSP.Approximation.DetMachine

/-- The Turing machine of a coin machine of the coin bridge, viewed as a coin machine here. -/
def toCoin (M : HypergraphUnreliability.FPRAS.CoinMachine) : CoinMachine where
  tm := M.tm
  finiteAlphabet := M.finiteAlphabet
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  kCoin := M.kCoin
  coin_ne_input := M.coin_ne_input
  coin_ne_output := M.coin_ne_output
  coinAlphabet := M.coinAlphabet

lemma bridgeInput_nil (w : List Bool) :
    HypergraphUnreliability.FPRAS.bridgeInput w [] = frame w := by
  simp [HypergraphUnreliability.FPRAS.bridgeInput, HypergraphUnreliability.FPRAS.doubledCode, frame]

lemma countCode_zero : HypergraphUnreliability.FPRAS.bridgeCountCode 0 = [false] := by
  simp [HypergraphUnreliability.FPRAS.bridgeCountCode]

end STOC2027BoolCSP.Approximation.DetMachine

open STOC2027BoolCSP.Approximation.DetMachine in
theorem solution (F : List Bool → List Bool)
    (hF : Turing.MultiTapeTM.ComputableInPolyTime F (Function.Embedding.refl _)
      (Function.Embedding.refl _)) :
    ∃ (M : CoinMachine) (p : Polynomial ℕ), ∀ w : List Bool,
      M.HaltsWithin w [] (p.eval w.length) (F w) := by
  have h1 : ComputableInPolyTime
      (fun w => HypergraphUnreliability.FPRAS.bridgeCountCode ((fun _ => 0) w) ++ w)
      (Function.Embedding.refl _) (Function.Embedding.refl _) := by
    simp only [countCode_zero]
    exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.bitsAppend
      (ComputableTidilyInPolyTime.const _) ComputableTidilyInPolyTime.id')
  have h3 : ComputableInPolyTime (fun x => F (unframe x))
      (Function.Embedding.refl _) (Function.Embedding.refl _) :=
    ComputableInPolyTime.of_tidy (hF.tidy.comp ComputableTidilyInPolyTime.unframe)
  obtain ⟨M, p, hM⟩ := HypergraphUnreliability.FPRAS.coin_bridge (fun _ => 0) _ h1 h3
  refine ⟨toCoin M, p, fun w => ?_⟩
  obtain ⟨s, c, hs, hcfg, hl, hout, _⟩ := hM w [] (le_refl _)
  refine ⟨s, c, by simpa using hs, hcfg, hl, ?_⟩
  change List.map (⇑M.outputAlphabet) (c.stk M.tm.k₁) = F w
  rw [hout]
  simp [bridgeInput_nil, unframe_frame]
